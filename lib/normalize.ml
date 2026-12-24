module Name = struct
  type t = string * int [@@deriving eq, ord]

  let tombstone = ("", -999)
  let is_tombstone n = n == tombstone
  let pp fmt n =
    if is_tombstone n then Format.pp_print_string fmt "tombstone"
    else
      match n with
      | s, -1 -> Format.pp_print_string fmt s
      | s, d -> Format.fprintf fmt "%s_%d" s d
  let label (s, _) = s
  let index (_, i) = i
  let update_index i ((s, _) as n) = if is_tombstone n then n else (s, i)
end

module NameSet = struct
  include CCSet.Make (Name)
  let pp = pp Name.pp
end

module NameHashtbl = CCHashtbl.Make (struct
  include Name
  let equal = equal
  let hash = Hashtbl.hash
end)

module Target = struct
  type reg = Ast.typ * Name.t [@@deriving show]
  let pp_reg fmt (typ, name) =
    Format.fprintf fmt "%a:%a" Name.pp name Ast.pp_typ typ
  let show_reg = Format.asprintf "%a" pp_reg
  let equal_reg (_, n1) (_, n2) = Name.equal n1 n2
  type regs = reg list [@@deriving show, eq]
  let pp_regs fmt regs =
    pp_regs fmt @@ List.filter (fun n -> not (Name.is_tombstone (snd n))) regs
  let show_regs regs =
    show_regs @@ List.filter (fun n -> not (Name.is_tombstone (snd n))) regs
  let equal_regs a b =
    equal_regs
      (List.filter (fun n -> not (Name.is_tombstone (snd n))) a)
      (List.filter (fun n -> not (Name.is_tombstone (snd n))) b)

  module Operand = struct
    type label = int * string [@@deriving show, eq]
    type 'a t =
      | Const of int64
      | Reg of reg
      | Label of Ast.typ * label * 'a ts
    and 'a ts = 'a t list [@@deriving eq]
    let rec pp pp_instr fmt = function
      | Const c -> Format.fprintf fmt "$%Ld" c
      | Reg r -> Format.fprintf fmt "%%%a" pp_reg r
      | Label (_, l, args) ->
        Format.fprintf fmt "%a(%a)" pp_label l
          (Format.pp_print_list ~pp_sep:Utils.pp_sep (pp pp_instr))
          args

    and pp_ts pp_instr = Format.pp_print_list ~pp_sep:Utils.pp_sep (pp pp_instr)

    and show_ts pp_instr = Format.asprintf "%a" (pp_ts pp_instr)
    let label typ l ops = Label (typ, l, ops)
    let destruct_label = function
      | Label (typ, l, ops) -> Some (typ, l, ops)
      | _ -> None
    let tombstone = Reg (Ast.TVoid, Name.tombstone)
    let is_tombstone = function
      | Reg (_, r) -> Name.is_tombstone r
      | _ -> false
    let pp_ts f fmt operands =
      pp_ts f fmt @@ List.filter (fun o -> not (is_tombstone o)) operands
    let show_ts f operands =
      show_ts f @@ List.filter (fun o -> not (is_tombstone o)) operands
    let equal_ts f a b =
      equal_ts f
        (List.filter (fun o -> not (is_tombstone o)) a)
        (List.filter (fun o -> not (is_tombstone o)) b)
    type 'a operand = 'a t [@@deriving show, eq]
    type 'a operands = 'a ts [@@deriving show, eq]
  end
  include Operand
  include Instruction.Make (Operand)
  module Reg = struct
    type t = reg [@@deriving show, eq]
    let compare (_, n1) (_, n2) = Name.compare n1 n2
    let tombstone = (Ast.TVoid, Name.tombstone)
    let is_tombstone (_, r) = Name.is_tombstone r
    let of_operand = function
      | Reg r -> Some r
      | _ -> None
    let to_operand r = Reg r
  end
  module RegSet = struct
    include CCSet.Make (Reg)
    let pp = pp Reg.pp
  end

  let rec regset_of_operand = function
    | Const _ -> RegSet.empty
    | Label (_, _, args) ->
      args
      |> List.filter (fun n -> not (is_tombstone n))
      |> List.fold_left
           (fun acc o -> RegSet.union acc (regset_of_operand o))
           RegSet.empty
    | Reg reg ->
      if Reg.is_tombstone reg then RegSet.empty else RegSet.singleton reg

  let name (s : string) : Name.t = (s, -1)
  let reg typ r = Reg (typ, name r)

  let uses instr =
    srcs instr |> List.map regset_of_operand
    |> List.fold_left RegSet.union RegSet.empty
  let defs instr =
    dests instr |> List.map regset_of_operand
    |> List.fold_left RegSet.union RegSet.empty

  let is_side_effectful = function
    | Call _ | Return _ | Alloca _ | Store _ -> true
    | Assign (lab, _) when Option.is_some (destruct_label lab) -> true
    | Assign
        ( (Reg (typ1, _) | Label (typ1, _, _)),
          (Reg (typ2, _) | Label (typ2, _, _)) )
      when not (Ast.equal_typ typ1 typ2) ->
      true
    | _ -> false
end

let names_of_regs regs =
  regs |> Target.RegSet.to_list |> List.map snd |> NameSet.of_list

module Cfg = Graph.Make (Target)
module Writer = struct
  module Target' = Instruction.Writer.Instruction.Make (Target.Operand) (Target)
  include Target'
  include Instruction.Writer.Graph.Make (Cfg) (Target')
end
module Flow = Dataflow.Make (Cfg)
module type Fresh = sig
  val fresh : Ast.typ -> Target.reg
  val new_label : unit -> Cfg.label
  val reset_names : unit -> unit
  val reset_labels : unit -> unit
end
module Fresh () : Fresh = struct
  let c = ref (-1)
  let fresh typ =
    incr c;
    (typ, Target.name ("tmp" ^ string_of_int !c))

  let l = ref 0
  let new_label () =
    incr l;
    let i = !l in
    (i, "label" ^ string_of_int i)

  let reset_names () = c := -1
  let reset_labels () = l := 0
end

(** Raw array and record values don't exist in the backend, so convert them into
    pointers *)
let convert_type = function
  | (Ast.TArray _ | Ast.TRecord _) as typ -> Ast.TPointer typ
  | typ -> typ

let normalize (module Fresh : Fresh) (globals : Ast.global_def list)
    (stmt : Ast.Typed.stmt) : Ast.global_def list * Cfg.graph =
  let open Fresh in
  let ( let* ) = ( @@ ) in
  let label l =
    if Lazy.is_val l then Cfg.label (Lazy.force l) else fun a -> a
  in
  let globals = ref globals in
  let rec go_expr (exp : Ast.Typed.expr) (k : Target.operand -> Cfg.nodes) :
      Cfg.nodes =
    match snd exp with
    | Ast.Typed.Int i -> k (Target.Const i)
    | Char c -> k (Target.Const (Int64.of_int (int_of_char c)))
    | Bool b -> k (Target.Const (if b then 1L else 0L))
    | Double d ->
      (* emit global float constant, and return label to it *)
      let typ = fst exp in
      let id = Name.label (snd (fresh typ)) in
      globals := { id; typ; value = Initialized (ConstDouble d) } :: !globals;
      k (Target.Label (typ, (-1, id), []))
    | String s ->
      (* emit global string constant, and return label to it *)
      let typ = Ast.TArray (TChar, 0, String.length s) in
      let id = Name.label (snd (fresh typ)) in
      globals := { id; typ; value = Initialized (ConstString s) } :: !globals;
      k (Target.Label (TPointer typ, (-1, id), []))
    | Global v -> k (Target.Label (convert_type (fst exp), (-1, v), []))
    | Var v -> k (Target.reg (convert_type (fst exp)) v)
    | Uop (uop, e) ->
      let* e = go_expr e in
      let tmp = Target.Reg (fresh (fst exp)) in
      let rest = k tmp in
      fun zgraph ->
        Cfg.instruction (Target.uop uop ~src:e ~dest:tmp) @@ rest @@ zgraph
    | Array (((elem_typ, _) as init_expr), size) ->
      let* init_expr = go_expr init_expr in
      let array = Target.Reg (fresh (convert_type (fst exp))) in
      let initializers =
        List.fold_right
          (fun i f ->
            fun zgraph ->
             let ptr = Target.Reg (fresh (TPointer elem_typ)) in
             Cfg.instruction
               (Target.GetElementPtr
                  ( ptr,
                    fst exp,
                    array,
                    [ (TInteger64, Target.Const (Int64.of_int i)) ] ))
             @@ Cfg.instruction (Target.Store (ptr, init_expr))
             @@ f zgraph)
          (CCList.range 0 (size - 1))
          (fun zgraph -> zgraph)
      in
      let rest = k array in
      fun zgraph ->
        Cfg.instruction (Target.Alloca (array, Ast.sizeof (fst exp)))
        @@ initializers @@ rest @@ zgraph
    | Bop (bop, e1, e2) ->
      let* e1 = go_expr e1 in
      let* e2 = go_expr e2 in
      let tmp = Target.Reg (fresh (fst exp)) in
      let rest = k tmp in
      fun zgraph ->
        Cfg.instruction (Target.bop bop ~src1:e1 ~src2:e2 ~dest:tmp)
        @@ rest @@ zgraph
    | Call (f, es) ->
      let f_typ = Ast.TPointer (TFunction (List.map fst es, Some (fst exp))) in
      go_call ~typ:(fst exp) (Target.Label (f_typ, (-1, f), [])) es k
    | Deref e ->
      let* e = go_expr e in
      begin match fst exp with
      | (TArray _ | TRecord _) as typ ->
        let tmp = Target.Reg (fresh (TPointer typ)) in
        let rest = k tmp in
        fun zgraph ->
          Cfg.instruction (Target.assign ~dest:tmp ~src:e) @@ rest @@ zgraph
      | _ ->
        let tmp = Target.Reg (fresh (fst exp)) in
        let rest = k tmp in
        fun zgraph -> Cfg.instruction (Target.Load (tmp, e)) @@ rest @@ zgraph
      end
    | Addrof _ -> failwith "Addrof normalization not implemented yet"
    | ArrayIndex
        ( (((Ast.TArray (elem_typ, min_bound, _) as array_typ), _) as array),
          ((index_typ, _) as index) ) ->
      let* array = go_expr array in
      let* index = go_expr index in
      let tmp1 = Target.Reg (fresh index_typ) in
      let tmp2 = Target.Reg (fresh (TPointer elem_typ)) in
      let rest = k tmp2 in
      fun zgraph ->
        Cfg.instruction
          (Target.bop Ast.Sub ~dest:tmp1 ~src1:index
             ~src2:(Const (Int64.of_int min_bound)))
        @@ Cfg.instruction
             (Target.GetElementPtr
                (tmp2, array_typ, array, [ (index_typ, tmp1) ]))
        @@ rest @@ zgraph
    | ArrayIndex _ -> failwith "Unknown type for array index"
    | RecordField (((TRecord fields, _) as record), field) ->
      let find_field field =
        let rec go idx = function
          | (field', typ) :: rest ->
            if field = field' then Some (idx, typ) else go (idx + 1) rest
          | [] -> None
        in
        go 0
      in
      begin match find_field field fields with
      | Some (index, field_typ) ->
        let* record = go_expr record in
        let tmp = Target.Reg (fresh (TPointer field_typ)) in
        let rest = k tmp in
        fun zgraph ->
          Cfg.instruction
            (Target.GetElementPtr
               ( tmp,
                 TRecord fields,
                 record,
                 [ (TInteger64, Const (Int64.of_int index)) ] ))
          @@ rest @@ zgraph
      | None ->
        failwith
        @@ Format.asprintf "normalize: record field %s doesn't exist on type %a"
             field Ast.pp_typ (TRecord fields)
      end
    | RecordField (record, field) ->
      failwith
      @@ Format.asprintf "normalize: invalid record field %s on %a" field
           Ast.Typed.pp_expr record
    | Cast (typ, expr) ->
      let* src = go_expr expr in
      let src =
        match src with
        | Target.Reg (_typ, r) -> Target.Reg (convert_type typ, r)
        | Target.Label (_typ, l, args) -> Label (convert_type typ, l, args)
        | Target.Const c -> Const c
      in
      k src
  and short_circuit t f = function
    | _, Ast.Typed.Bool b -> Cfg.branch (if b then t else f)
    | _, Uop (Ast.Not, e) -> short_circuit f t e
    | _, Bop (Ast.And, e1, e2) ->
      let t' = new_label () in
      fun zgraph ->
        short_circuit t' f e1 @@ Cfg.label t' @@ short_circuit t f e2 @@ zgraph
    | _, Bop (Ast.Or, e1, e2) ->
      let f' = new_label () in
      fun zgraph ->
        short_circuit t f' e1 @@ Cfg.label f' @@ short_circuit t f e2 @@ zgraph
    | _, Bop (bop, e1, e2) ->
      let* e1 = go_expr e1 in
      let* e2 = go_expr e2 in
      let cond = Target.cond_of_bop bop in
      Cfg.cbranch ~args:[ e1; e2 ] cond ~ifso:t ~ifnot:f
    | expr ->
      let* expr = go_expr expr in
      Cfg.cbranch ~args:[ expr; Const 0L ] EQ ~ifso:f ~ifnot:t
  and go_call ?(typ = Ast.TVoid) f es k =
    let rec go acc = function
      | e :: es ->
        let* e = go_expr e in
        go (e :: acc) es
      | [] ->
        let es = List.rev acc in
        let tmp = Target.Reg (fresh (convert_type typ)) in
        let rest = k tmp in
        fun zgraph ->
          Cfg.instruction (Target.call ~dest:tmp f es) @@ rest @@ zgraph
    in
    go [] es
  and go_stmt (next : Cfg.label Lazy.t) : Ast.Typed.stmt -> Cfg.nodes = function
    | Ast.Typed.Declare (x, typ) ->
      begin match typ with
      | TRecord _ | TArray _ ->
        let x = Target.reg (TPointer typ) x in
        Cfg.instruction (Target.Alloca (x, Ast.sizeof typ))
      | _ -> Fun.id
      end
    | Assign (((Ast.TRecord fields, _) as dest), src) ->
      let* dest = go_expr dest in
      let* src = go_expr src in
      List.fold_right
        (fun (i, typ) k ->
          let i = Int64.of_int i in
          fun zgraph ->
            let load_ptr = Target.Reg (fresh (TPointer typ)) in
            let store_ptr = Target.Reg (fresh (TPointer typ)) in
            let value = Target.Reg (fresh typ) in
            Cfg.instruction
              (Target.GetElementPtr
                 ( load_ptr,
                   TRecord fields,
                   src,
                   [ (TInteger64, Target.Const i) ] ))
            @@ Cfg.instruction
                 (Target.GetElementPtr
                    ( store_ptr,
                      TRecord fields,
                      dest,
                      [ (TInteger64, Target.Const i) ] ))
            @@ Cfg.instruction (Target.Load (value, load_ptr))
            @@ Cfg.instruction (Target.Store (store_ptr, value))
            @@ k zgraph)
        (List.mapi (fun i (_, typ) -> (i, typ)) fields)
        (fun zgraph -> zgraph)
    | Assign ((_, Deref ptr), value) ->
      let* ptr = go_expr ptr in
      let* value = go_expr value in
      Cfg.instruction (Target.Store (ptr, value))
    | Assign (v, e) ->
      let* v = go_expr v in
      let* e = go_expr e in
      Cfg.instruction @@ Target.assign ~dest:v ~src:e
    | Group stmts ->
      let len = List.length stmts in
      let stmts =
        List.mapi
          (fun i stmt ->
            if i = len - 1 then go_stmt next stmt
            else
              let next = lazy (new_label ()) in
              let stmt = go_stmt next stmt in
              fun zgraph -> stmt @@ label next @@ zgraph)
          stmts
      in
      List.fold_right ( @@ ) stmts
    | If (test, thn, Group []) ->
      let t = new_label () in
      let branch_cond = short_circuit t (Lazy.force next) test in
      let thn = go_stmt next thn in
      fun zgraph -> branch_cond @@ Cfg.label t @@ thn @@ zgraph
    | If (test, thn, els) ->
      let t = new_label () in
      let f = new_label () in
      let branch_cond = short_circuit t f test in
      let thn = go_stmt next thn in
      let els = go_stmt next els in
      let jump = Cfg.branch (Lazy.force next) in
      fun zgraph ->
        branch_cond @@ Cfg.label t @@ thn @@ jump @@ Cfg.label f @@ els
        @@ zgraph
    | While (test, body) ->
      let begin_label = new_label () in
      let t = new_label () in
      let branch_cond = short_circuit t (Lazy.force next) test in
      let body = go_stmt (lazy begin_label) body in
      fun zgraph ->
        Cfg.label begin_label @@ branch_cond @@ Cfg.label t @@ body
        @@ Cfg.branch begin_label @@ zgraph
    | Call (f, es) ->
      let f_typ = Ast.TPointer (TFunction (List.map fst es, None)) in
      go_call (Target.Label (f_typ, (-1, f), [])) es Fun.(const id)
    | Alloca (x, ty, size) ->
      Cfg.instruction (Target.Alloca (Target.reg (TPointer ty) x, size))
  in
  let next = lazy (new_label ()) in
  let stmt = go_stmt next stmt in
  (!globals, Cfg.unfocus (stmt @@ label next @@ Cfg.focus_entry Cfg.empty))

let set_return ret_typ fn_name (graph : Cfg.graph) : Cfg.graph =
  let zblock, rest = Cfg.focus_exit graph in
  match zblock with
  | head, Last Exit ->
    let fn_name = Target.reg (convert_type ret_typ) fn_name in
    Cfg.unfocus ((head, Last (Return (Target.return ~uses:[ fn_name ]))), rest)
  | _ -> graph
