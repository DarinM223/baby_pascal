open struct
  let register_index name =
    if String.length name < 2 then None
    else
      try Some (int_of_string (String.sub name 1 (String.length name - 1)))
      with Failure _ -> None

  let numbered_register prefix max_index name =
    match register_index name with
    | Some i when i >= 0 && i <= max_index ->
      Some (String.make 1 prefix ^ string_of_int i)
    | _ -> None

  let lower_to_width (width, reg) =
    match reg.[0] with
    | 'x' | 'w' ->
      let prefix =
        match width with
        | 1 | 2 | 4 -> 'w'
        | 8 -> 'x'
        | _ -> invalid_arg "lower_to_width: unsupported integer width"
      in
      begin match numbered_register prefix 30 reg with
      | Some lowered -> lowered
      | None -> invalid_arg "lower_to_width: invalid GPR"
      end
    | 'b' | 'h' | 's' | 'd' | 'q' | 'v' ->
      let prefix =
        match width with
        | 1 -> 'b'
        | 2 -> 'h'
        | 4 -> 's'
        | 8 -> 'd'
        | 16 -> 'q'
        | _ -> invalid_arg "lower_to_width: unsupported FP width"
      in
      begin match numbered_register prefix 31 reg with
      | Some lowered -> lowered
      | None -> invalid_arg "lower_to_width: invalid SIMD/FP register"
      end
    | _ -> invalid_arg "lower_to_width: unknown register"
end

let width_of_typ = function
  | Ast.TArray _ | TRecord _ -> 8
  | typ -> Ast.sizeof typ

module Target = struct
  type label = Normalize.Target.label [@@deriving show, eq]
  type reg_class =
    | Int
    | Float
  [@@deriving eq]
  let reg_class_of_type = function
    | Ast.TDouble | TSingle -> Float
    | _ -> Int
  let pp_reg_class fmt = function
    | Int -> Format.fprintf fmt ""
    | Float -> Format.fprintf fmt "f"

  type physical_reg = int * reg_class * int * string [@@deriving eq]
  let pp_physical_reg fmt (_, _, _, s) = Format.fprintf fmt "%s" s
  let show_physical_reg phys = Format.asprintf "%a" pp_physical_reg phys

  type reg_constr =
    | Any
    | OnReg
    | OnStack
    | UsePhysical of physical_reg
    | ReuseOperand of virtual_reg
  and virtual_reg = {
    id : int;
    reg_class : reg_class;
    width : int;
    reg : reg ref;
    reg_constr : reg_constr ref;
  }
  and reg =
    | Physical of physical_reg
    | Virtual of virtual_reg
    | Tombstone
  [@@deriving show]
  let show_reg_class = Format.asprintf "%a" pp_reg_class
  let rec pp_reg_constr fmt = function
    | Any -> Format.fprintf fmt "any"
    | OnReg -> Format.fprintf fmt "reg"
    | OnStack -> Format.fprintf fmt "stack"
    | UsePhysical r -> Format.fprintf fmt "(%%%a)" pp_reg (Physical r)
    | ReuseOperand r -> Format.fprintf fmt "(reuse=%%%d)" r.id

  and pp_reg fmt = function
    | Physical (_, _, _, s) -> Format.fprintf fmt "%s" s
    | Virtual v ->
      begin match !(v.reg) with
      | Physical _ as r -> Format.fprintf fmt "%a(%d)" pp_reg r v.id
      | _ ->
        Format.fprintf fmt "%d%a%a" v.id pp_reg_class v.reg_class pp_reg_constr
          !(v.reg_constr)
      end
    | Tombstone -> ()
  let show_reg_constr = Format.asprintf "%a" pp_reg_constr
  let show_reg = Format.asprintf "%a" pp_reg
  let index = function
    | Physical (id, _, _, _) -> id
    | Virtual v -> v.id
    | Tombstone -> failwith "index: got tombstone"
  let equal_reg r1 r2 =
    match (r1, r2) with
    | Physical (id1, _, _, _), Physical (id2, _, _, _) -> id1 = id2
    | Virtual v1, Virtual v2 -> v1.id = v2.id
    | _ -> false

  type regs = reg list [@@deriving show, eq]
  type cond_code =
    | Eq
    | Ne
    | Gt
    | Ge
    | Lt
    | Le
  [@@deriving eq]
  let pp_cond_code fmt = function
    | Eq -> Format.fprintf fmt "eq"
    | Ne -> Format.fprintf fmt "ne"
    | Gt -> Format.fprintf fmt "gt"
    | Ge -> Format.fprintf fmt "ge"
    | Lt -> Format.fprintf fmt "lt"
    | Le -> Format.fprintf fmt "le"
  let show_cond_code = Format.asprintf "%a" pp_cond_code

  type operand =
    | Imm of int
    | Reg of reg
    | ConditionCode of cond_code
    | MemAddr of {
        base : reg;
        index : reg;
        scale : int;
        displacement : int;
        preindexed : bool;
      }
    | StackSlot of {
        relative_to_base : bool;
            (** if true, then offset is added to base pointer (the original
                stack pointer) instead of the current stack pointer *)
        offset : int -> int; [@equal fun a b -> a 0 = b 0 && a 8 = b 8]
      }
    | Label of {
        typ : Ast.typ;
        label : label;
        args : operand list;
      }
  [@@deriving eq]
  let rec pp_operand' pp_reg fmt = function
    | Imm i -> Format.fprintf fmt "#%d" i
    | ConditionCode code -> Format.fprintf fmt "%a" pp_cond_code code
    | Reg r -> Format.fprintf fmt "%a" pp_reg r
    | MemAddr { displacement = 0; base; scale = 0; _ } ->
      Format.fprintf fmt "[%a]" pp_reg base
    | MemAddr { displacement; base; scale = 0; preindexed = true; _ } ->
      Format.fprintf fmt "[%a, %d]!" pp_reg base displacement
    | MemAddr { displacement; base; scale = 0; preindexed = false; _ } ->
      Format.fprintf fmt "[%a, %d]" pp_reg base displacement
    | MemAddr { displacement = 0; base; scale; index; _ } ->
      Format.fprintf fmt "[%a, %a, lsl %d]" pp_reg base pp_reg index
        (int_of_float (log (float_of_int scale) /. log 2.))
    | MemAddr _ ->
      failwith
        "Memory address with nonzero displacement and scale not allowed in \
         AARCH64"
    | StackSlot { relative_to_base; offset; _ } ->
      let offset = offset 0 in
      if relative_to_base then Format.fprintf fmt "[fp, %d]" offset
      else if offset < 0 then
        Format.fprintf fmt "[sp, $STACK_SIZE - %d]" (abs offset)
      else Format.fprintf fmt "[sp, $STACK_SIZE + %d]" offset
    | Label { label; args = []; _ } -> Format.fprintf fmt "%s" (snd label)
    | Label { label; args; _ } ->
      Format.fprintf fmt "%s(%a)" (snd label)
        (Format.pp_print_list ~pp_sep:Utils.pp_sep (pp_operand' pp_reg))
        args
  let pp_operand = pp_operand' pp_reg
  let show_operand = Format.asprintf "%a" (pp_operand' pp_reg)
  let reg reg = Reg reg
  let destruct_reg = function
    | Reg r -> Some r
    | _ -> None
  let is_memaddr = function
    | MemAddr _ -> true
    | _ -> false
  let label typ label args = Label { typ; label; args }
  let destruct_label = function
    | Label { typ; label; args } -> Some (typ, label, args)
    | _ -> None
  let rec fold_reg_operand (f : 'a -> reg -> 'a * reg) (acc : 'a) = function
    | Reg r ->
      let acc, r = f acc r in
      (acc, Reg r)
    | ConditionCode code -> (acc, ConditionCode code)
    | MemAddr ({ base : reg; index : reg; _ } as addr) ->
      let acc, base = f acc base in
      let acc, index = f acc index in
      (acc, MemAddr { addr with base; index })
    | Label l ->
      let acc, args = List.fold_left_map (fold_reg_operand f) acc l.args in
      (acc, Label { l with args })
    | (Imm _ | StackSlot _) as op -> (acc, op)
  let rec subst_reg_operand subst_reg = function
    | Reg r -> Reg (subst_reg r)
    | ConditionCode code -> ConditionCode code
    | MemAddr ({ base : reg; index : reg; _ } as addr) ->
      MemAddr { addr with base = subst_reg base; index = subst_reg index }
    | Label l ->
      Label { l with args = List.map (subst_reg_operand subst_reg) l.args }
    | (Imm _ | StackSlot _) as op -> op
  let to_colored =
    let to_colored_reg = function
      | Virtual { reg; _ } -> !reg
      | reg -> reg
    in
    subst_reg_operand to_colored_reg

  module Reg = struct
    type t = reg
    let is_tombstone = function
      | Tombstone -> true
      | _ -> false
    let tombstone = Tombstone
    let of_operand = function
      | Reg r -> Some r
      | _ -> None
    let to_operand r = Reg r
    let equal r1 r2 = Int.equal (index r1) (index r2)
    let compare r1 r2 = Int.compare (index r1) (index r2)
    let hash r = CCInt.hash (index r)
    let reg = function
      | Virtual v -> !(v.reg)
      | r -> r
    let reg_class = function
      | Virtual v -> v.reg_class
      | Physical (_, clz, _, _) -> clz
      | Tombstone ->
        failwith
          "reg_class: attempted to get the register class of a tombstone \
           register"
    let width = function
      | Virtual v -> v.width
      | Physical (_, _, width, _) -> width
      | Tombstone -> failwith "cannot get width of tombstone"
    let lower_to_width width = function
      | Virtual v -> Virtual { v with width }
      | Physical (id, clz, _width, reg) ->
        Physical (id, clz, width, lower_to_width (width, reg))
      | Tombstone -> Tombstone
  end
  module RegSet = CCSet.Make (Reg)
  module RegMap = CCMap.Make (Reg)
  module RegHashtbl = CCHashtbl.Make (Reg)
  let is_tombstone = function
    | Reg Tombstone -> true
    | _ -> false

  type operands = operand list [@@deriving show, eq]
  type pcopy = (operand * operand) list [@@deriving show, eq]
  type instr = {
    instr : string;
    defs : operands;
    uses : operands;
    hidden_uses : int;
    hidden_defs : int;
    clobber_regs : RegSet.t;
  }
  [@@deriving eq]
  let is_pcopy instr = instr.instr = "pcopy"
  let clobber_regs instr = instr.clobber_regs
  let with_clobber_regs regs instr = { instr with clobber_regs = regs }

  let pp_instr fmt i =
    if is_pcopy i then
      let pad_uses =
        List.append i.uses
          (List.init
             (List.length i.defs - List.length i.uses)
             (fun _ -> Reg Tombstone))
      in
      Format.fprintf fmt "pcopy %a" pp_pcopy (List.combine i.defs pad_uses)
    else
      let pp_operands = Format.pp_print_list ~pp_sep:Utils.pp_sep pp_operand in
      Format.fprintf fmt "%s %a" i.instr pp_operands (i.defs @ i.uses)
  let show_instr = Format.asprintf "%a" pp_instr

  let modify_uses f i =
    let uses, hidden_uses = f ~uses:i.uses ~num_hidden:i.hidden_uses in
    { i with uses; hidden_uses }
  let modify_defs f i =
    let defs, hidden_defs = f ~defs:i.defs ~num_hidden:i.hidden_defs in
    { i with defs; hidden_defs }
  let num_hidden_uses i = i.hidden_uses
  let num_hidden_defs i = i.hidden_defs

  let srcs i = i.uses @ List.filter is_memaddr i.defs
  let dests i = List.filter (fun op -> not (is_memaddr op)) i.defs
  let fold_uses f init i =
    let res, uses =
      List.fold_left_map
        (fun acc op -> if is_tombstone op then (acc, op) else f acc op)
        init i.uses
    in
    (* Memory address definitions are actually treated like uses,
       since they use an existing register and don't define any
       new ones. *)
    let res, defs =
      List.fold_left_map
        (fun acc op -> if is_memaddr op then f acc op else (acc, op))
        res i.defs
    in
    (res, { i with uses; defs })
  let map_uses f i = snd (fold_uses (fun _ op -> ((), f op)) () i)
  let map_reg_uses f = map_uses (subst_reg_operand f)
  let fold_reg_uses f = fold_uses (fold_reg_operand f)
  let fold_defs f init i =
    let res, defs =
      List.fold_left_map
        (fun acc op ->
          (* Because memory address definitions are treated like uses,
             they aren't treated as definitions either. So they don't
             need to be iterated over. *)
          if is_tombstone op || is_memaddr op then (acc, op) else f acc op)
        init i.defs
    in
    (res, { i with defs })
  let map_defs f i = snd (fold_defs (fun _ op -> ((), f op)) () i)
  let fold_reg_defs f = fold_defs (fold_reg_operand f)

  let uses instr =
    fst
    @@ fold_reg_uses
         (fun acc reg -> (RegSet.add reg acc, reg))
         RegSet.empty instr
  let defs instr =
    fst
    @@ fold_reg_defs
         (fun acc reg -> (RegSet.add reg acc, reg))
         RegSet.empty instr

  type cond = Graph.Cond.t [@@deriving show, eq]
  let constrained physical_reg = function
    | Physical p ->
      if p <> physical_reg then
        failwith "constrained: physical registers conflict"
      else Physical p
    | Virtual v ->
      v.reg_constr := UsePhysical physical_reg;
      Virtual v
    | Tombstone -> failwith "constrained: got tombstone"
  let reuse reg = function
    | Physical _ -> failwith "reuse: expected virtual register"
    | Virtual v ->
      begin match reg with
      | Virtual vreg -> v.reg_constr := ReuseOperand vreg
      | _ -> ()
      end;
      Virtual v
    | Tombstone -> failwith "reuse: got tombstone"
  let reuse_op op dest =
    match (op, dest) with
    | Reg reg, Reg dest -> Reg (reuse reg dest)
    | _ -> failwith "reuse_op: expected register"

  let instr instr ~defs ~uses =
    {
      instr;
      defs;
      uses;
      hidden_defs = 0;
      hidden_uses = 0;
      clobber_regs = RegSet.empty;
    }
  let goto label args =
    instr "b" ~defs:[] ~uses:[ Label { typ = TInteger64; label; args } ]
  let int_cond_mapping =
    Graph.Cond.
      [
        (LT, "b.lt");
        (LE, "b.le");
        (GT, "b.gt");
        (GE, "b.ge");
        (EQ, "b.eq");
        (NE, "b.ne");
      ]
  let float_cond_mapping = int_cond_mapping

  let cbranch ~args cond l1 l1args l2 l2args =
    let is_float =
      List.exists
        (function
          | Reg reg when Reg.reg_class reg = Float -> true
          | Label { typ; _ } when reg_class_of_type typ = Float -> true
          | _ -> false)
        args
    in
    let typ = if is_float then Ast.TDouble else TInteger64 in
    let jmp = snd @@ List.find (fun (c, _) -> cond = c) int_cond_mapping in
    instr jmp
      ~uses:
        (Label { typ; label = l1; args = l1args }
        :: Label { typ; label = l2; args = l2args }
        :: args)
      ~defs:[]
  let return ~uses = instr "ret" ~uses ~defs:[]
  let mov ~dest ~src =
    let reg_class_of op = Option.map Reg.reg_class (destruct_reg op) in
    match destruct_label src with
    | Some ((Ast.TArray _ | TRecord _), _, _) ->
      instr "adr" ~defs:[ dest ] ~uses:[ src ]
    | _ ->
      begin match (reg_class_of dest, reg_class_of src) with
      | Some Float, _ | _, Some Float ->
        instr "fmov" ~defs:[ dest ] ~uses:[ src ]
      | _ -> instr "mov" ~defs:[ dest ] ~uses:[ src ]
      end
  let pcopy ~dests ~srcs = instr "pcopy" ~defs:dests ~uses:srcs
  let is_side_effectful _ = true
end

module Regs = struct
  open struct
    let counter = ref (-1)
    let new_reg clz s =
      incr counter;
      (!counter, clz, 8, s)
  end

  (* todo: handle overlapping subregisters *)
  let x0 = new_reg Target.Int "x0"
  let x1 = new_reg Target.Int "x1"
  let x2 = new_reg Target.Int "x2"
  let x3 = new_reg Target.Int "x3"
  let x4 = new_reg Target.Int "x4"
  let x5 = new_reg Target.Int "x5"
  let x6 = new_reg Target.Int "x6"
  let x7 = new_reg Target.Int "x7"
  let x8 = new_reg Target.Int "x8"
  let x9 = new_reg Target.Int "x9"
  let x10 = new_reg Target.Int "x10"
  let x11 = new_reg Target.Int "x11"
  let x12 = new_reg Target.Int "x12"
  let x13 = new_reg Target.Int "x13"
  let x14 = new_reg Target.Int "x14"
  let x15 = new_reg Target.Int "x15"
  let x16 = new_reg Target.Int "x16"
  let x17 = new_reg Target.Int "x17"
  let x18 = new_reg Target.Int "x18"
  let x19 = new_reg Target.Int "x19"
  let x20 = new_reg Target.Int "x20"
  let x21 = new_reg Target.Int "x21"
  let x22 = new_reg Target.Int "x22"
  let x23 = new_reg Target.Int "x23"
  let x24 = new_reg Target.Int "x24"
  let x25 = new_reg Target.Int "x25"
  let x26 = new_reg Target.Int "x26"
  let x27 = new_reg Target.Int "x27"
  let x28 = new_reg Target.Int "x28"
  let x29 = new_reg Target.Int "x29"
  let x30 = new_reg Target.Int "x30"
  let d0 = new_reg Target.Float "d0"
  let d1 = new_reg Target.Float "d1"
  let d2 = new_reg Target.Float "d2"
  let d3 = new_reg Target.Float "d3"
  let d4 = new_reg Target.Float "d4"
  let d5 = new_reg Target.Float "d5"
  let d6 = new_reg Target.Float "d6"
  let d7 = new_reg Target.Float "d7"
  let d8 = new_reg Target.Float "d8"
  let d9 = new_reg Target.Float "d9"
  let d10 = new_reg Target.Float "d10"
  let d11 = new_reg Target.Float "d11"
  let d12 = new_reg Target.Float "d12"
  let d13 = new_reg Target.Float "d13"
  let d14 = new_reg Target.Float "d14"
  let d15 = new_reg Target.Float "d15"
  let d16 = new_reg Target.Float "d16"
  let d17 = new_reg Target.Float "d17"
  let d18 = new_reg Target.Float "d18"
  let d19 = new_reg Target.Float "d19"
  let d20 = new_reg Target.Float "d20"
  let d21 = new_reg Target.Float "d21"
  let d22 = new_reg Target.Float "d22"
  let d23 = new_reg Target.Float "d23"
  let d24 = new_reg Target.Float "d24"
  let d25 = new_reg Target.Float "d25"
  let d26 = new_reg Target.Float "d26"
  let d27 = new_reg Target.Float "d27"
  let d28 = new_reg Target.Float "d28"
  let d29 = new_reg Target.Float "d29"
  let d30 = new_reg Target.Float "d30"
  let d31 = new_reg Target.Float "d31"
  let sp = new_reg Target.Int "sp"

  let start_virtual_counter = !counter

  let int_regs =
    [
      x0;
      x1;
      x2;
      x3;
      x4;
      x5;
      x6;
      x7;
      x8;
      x9;
      x10;
      x11;
      x12;
      x13;
      x14;
      x15;
      x16;
      x17;
      x18;
      x19;
      x20;
      x21;
      x22;
      x23;
      x24;
      x25;
      x26;
      x27;
      x28;
      x29;
      x30;
    ]
  let float_regs =
    [
      d0;
      d1;
      d2;
      d3;
      d4;
      d5;
      d6;
      d7;
      d8;
      d9;
      d10;
      d11;
      d12;
      d13;
      d14;
      d15;
      d16;
      d17;
      d18;
      d19;
      d20;
      d21;
      d22;
      d23;
      d24;
      d25;
      d26;
      d27;
      d28;
      d29;
      d30;
      d31;
    ]
  let int_caller_save = CCList.take 19 int_regs @ [ x30 ]
  let int_callee_save =
    List.filter
      (function
        | _, Target.Int, _, "x30" -> false
        | _ -> true)
      (CCList.drop 19 int_regs)
    @ [ sp ]
  let float_caller_save = CCList.take 8 float_regs @ CCList.drop 16 float_regs
  let float_callee_save = CCList.take 8 (CCList.drop 8 float_regs)
end

module Cfg = Graph.Make (Target)
module Flow = Dataflow.Make (Cfg)

module Printer = struct
  type label = Cfg.label
  let pp_label fmt (_, l) = Format.fprintf fmt "%s" l
  type first = Cfg.first =
    | Entry
    | Label of label * Cfg.info
  type middle = Cfg.middle = Instruction of Target.instr
  type last = Cfg.last =
    | Exit
    | Branch of Target.instr * label
    | CBranch of Target.instr * label * label
    | Return of Target.instr
  let pp_first fmt = function
    | Entry -> ()
    | Label (l, info) ->
      Format.fprintf fmt "%a(local=%b)(%a):" pp_label l info.local
        (Format.pp_print_list ~pp_sep:Utils.pp_sep Target.pp_reg)
        info.args
  let pp_middle fmt (Instruction instr) =
    Format.fprintf fmt "%a" Target.pp_instr instr
  let pp_last fmt = function
    | Exit -> Format.fprintf fmt "exit"
    | Branch (i, _) | CBranch (i, _, _) | Return i ->
      Format.fprintf fmt "%a" Target.pp_instr i

  type head = Cfg.head =
    | First of first
    | Head of head * middle
  let rec pp_head fmt = function
    | First f -> Format.fprintf fmt "%a@\n" pp_first f
    | Head (h, m) -> Format.fprintf fmt "%a  %a@\n" pp_head h pp_middle m
  type tail = Cfg.tail =
    | Last of last
    | Tail of middle * tail
  let rec pp_tail fmt = function
    | Last l -> Format.fprintf fmt "%a@\n" pp_last l
    | Tail (m, t) -> Format.fprintf fmt "%a@\n  %a" pp_middle m pp_tail t
  type block = first * tail
  let pp_block fmt (f, t) = Format.fprintf fmt "%a@\n  %a" pp_first f pp_tail t
  let pp_graph fmt =
    Cfg.Blocks.iter (fun _ block -> Format.fprintf fmt "%a" pp_block block)
end
module Writer = struct
  type label = Cfg.label
  let rec pp_reg fmt = function
    | Target.Physical (_, _, _, s) -> Format.fprintf fmt "%s" s
    | Virtual v ->
      begin match !(v.reg) with
      | Physical _ as r -> Format.fprintf fmt "%a" pp_reg r
      | _ ->
        failwith
        @@ Format.asprintf "Uncolored virtual register %d%a%a" v.id
             Target.pp_reg_class v.reg_class Target.pp_reg_constr
             !(v.reg_constr)
      end
    | Tombstone -> ()
  let pp_operand (stack_size, frame_pointer) fmt = function
    | Target.StackSlot { relative_to_base = true; offset } ->
      begin match frame_pointer with
      | Some reg -> Format.fprintf fmt "[%a, %d]" Target.pp_reg reg (offset 0)
      | None -> Format.fprintf fmt "[sp, %d]" (offset stack_size)
      end
    | Target.StackSlot { offset; _ } ->
      Format.fprintf fmt "[sp, %d]" (offset stack_size)
    | Label { label; _ } -> Format.fprintf fmt "%s" (snd label)
    | op -> Target.pp_operand' pp_reg fmt op
  let rec pp_instr ((stack_size, frame_pointer) as state) fmt i =
    (* Lower adr reg, [sp, off] to add reg, sp, off
       Needs to be here because only at the end is the full stack offset
       calculated for frame pointer relative offsets *)
    match i with
    | {
     Target.instr = "adr";
     uses = [ StackSlot { relative_to_base = true; offset } ];
     _;
    } ->
      begin match frame_pointer with
      | Some reg ->
        pp_instr state fmt
          { i with instr = "add"; uses = [ Reg reg; Imm (offset 0) ] }
      | None ->
        pp_instr state fmt
          {
            i with
            instr = "add";
            uses = [ Reg (Physical Regs.sp); Imm (offset stack_size) ];
          }
      end
    | {
     Target.instr = "adr";
     uses = [ StackSlot { relative_to_base = false; offset } ];
     _;
    } ->
      pp_instr state fmt
        {
          i with
          instr = "add";
          uses = [ Reg (Physical Regs.sp); Imm (offset stack_size) ];
        }
    | _ ->
      let pp_operands =
        Format.pp_print_list ~pp_sep:Utils.pp_sep (pp_operand state)
      in
      Format.fprintf fmt "%s %a" i.Target.instr pp_operands
        (List.filter
           (fun op -> not (Target.is_tombstone op))
           (CCList.drop i.hidden_defs i.defs @ CCList.drop i.hidden_uses i.uses))
  let pp_label fmt (_, l) = Format.fprintf fmt "%s" l
  type first = Cfg.first =
    | Entry
    | Label of label * Cfg.info
  type middle = Cfg.middle = Instruction of Target.instr
  type last = Cfg.last =
    | Exit
    | Branch of Target.instr * label
    | CBranch of Target.instr * label * label
    | Return of Target.instr
  let pp_first fmt = function
    | Entry -> ()
    | Label (l, _info) -> Format.fprintf fmt "%a:" pp_label l
  let pp_middle state fmt (Instruction instr) =
    Format.fprintf fmt "%a" (pp_instr state) instr
  let pp_last state fmt = function
    | Exit | Return _ -> Format.fprintf fmt "ret"
    | Branch (i, _) | CBranch (i, _, _) ->
      Format.fprintf fmt "%a" (pp_instr state) i

  type head = Cfg.head =
    | First of first
    | Head of head * middle
  let rec pp_head state fmt = function
    | First f -> Format.fprintf fmt "%a@\n" pp_first f
    | Head (h, m) ->
      Format.fprintf fmt "%a  %a@\n" (pp_head state) h (pp_middle state) m
  type tail = Cfg.tail =
    | Last of last
    | Tail of middle * tail
  let rec pp_tail state fmt = function
    | Last l -> Format.fprintf fmt "%a@\n" (pp_last state) l
    | Tail (m, t) ->
      Format.fprintf fmt "%a@\n  %a" (pp_middle state) m (pp_tail state) t
  type block = first * tail
  let pp_block state fmt (f, t) =
    Format.fprintf fmt "%a@\n  %a" pp_first f (pp_tail state) t
  let pp_graph state fmt =
    Cfg.Blocks.iter (fun _ block ->
        Format.fprintf fmt "%a" (pp_block state) block)
end

module Deadcode = Deadcode.Make (Target) (Cfg) (Flow)
module ExecfreqRequirements :
  Execfreq.Requirements with module Target = Target = struct
  module Target = Target
  let instr_name = fun i -> i.Target.instr
  let imm = function
    | Target.Imm i -> Some i
    | _ -> None
  let uses = fun i -> i.Target.uses
  let call = "bl"
  let ret = "ret"
  let cond_mapping = Target.int_cond_mapping
  let exit = "exit"
end
module SeqpcopyIntRequirements :
  Seqpcopy.Requirements with module Target = Target = struct
  module Target = Target
  let temp = Target.Reg (Target.Physical Regs.x10)
  let is_pcopy instr =
    Target.is_pcopy instr
    && Target.RegSet.for_all
         (fun reg -> Target.Reg.reg_class reg = Int)
         (Target.uses instr)
    && Target.RegSet.for_all
         (fun reg -> Target.Reg.reg_class reg = Int)
         (Target.defs instr)
  let mov = Target.mov
  let uses instr = List.map Target.to_colored instr.Target.uses
  let defs instr = List.map Target.to_colored instr.Target.defs
end
module SeqpcopyFloatRequirements :
  Seqpcopy.Requirements with module Target = Target = struct
  module Target = Target
  let temp = Target.Reg (Target.Physical Regs.d20)
  let is_pcopy instr =
    Target.is_pcopy instr
    && Target.RegSet.for_all
         (fun reg -> Target.Reg.reg_class reg = Float)
         (Target.uses instr)
    && Target.RegSet.for_all
         (fun reg -> Target.Reg.reg_class reg = Float)
         (Target.defs instr)
  let mov = Target.mov
  let uses instr = List.map Target.to_colored instr.Target.uses
  let defs instr = List.map Target.to_colored instr.Target.defs
end
module SequentializeInt = Seqpcopy.Make (Cfg) (SeqpcopyIntRequirements)
module SequentializeFloat = Seqpcopy.Make (Cfg) (SeqpcopyFloatRequirements)
