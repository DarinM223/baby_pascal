open Arm
module NameHashtbl = Normalize.NameHashtbl
module IntHashtbl = Utils.IntHashtbl

let ( let* ) = ( @@ )

module State = struct
  module Target = Target
  type t = {
    fresh_vreg : Target.reg_class -> int -> Target.reg;
    mapping : Target.operand NameHashtbl.t;
    vreg_block : Cfg.uid IntHashtbl.t;
    new_stack_slot : int -> Target.operand;
    mutable curr_block : Cfg.uid;
    mutable stack_offset : int;
    mutable stack_size : int;
    mutable frame_pointer : Target.reg option;
    mutable struct_return_arg_slot : Target.reg option;
  }

  let init () =
    let vreg_block = IntHashtbl.create Utils.hashtbl_size in
    let mapping = NameHashtbl.create Utils.hashtbl_size in
    let c = ref Regs.start_virtual_counter in
    let rec r =
      {
        fresh_vreg =
          (fun clz width ->
            incr c;
            IntHashtbl.replace vreg_block !c r.curr_block;
            let rec reg =
              Target.Virtual
                {
                  id = !c;
                  reg_class = clz;
                  width;
                  reg = ref reg;
                  reg_constr = ref Target.Any;
                }
            in
            reg);
        mapping;
        vreg_block;
        new_stack_slot =
          (fun size ->
            let slot = r.stack_offset in
            r.stack_offset <- r.stack_offset + size;
            r.stack_size <- r.stack_size + size;
            let offset stack_size = stack_size - (slot + size) in
            Target.StackSlot
              { relative_to_base = Option.is_some r.frame_pointer; offset });
        curr_block = Cfg.entry_uid;
        stack_offset = 0;
        stack_size = 0;
        frame_pointer = None;
        struct_return_arg_slot = None;
      }
    in
    r

  let assign_vreg { fresh_vreg; mapping; _ } clz = function
    | Undag.Target.Reg (typ, n) ->
      let vreg = fresh_vreg clz (Ast.sizeof typ) in
      NameHashtbl.add mapping n (Reg vreg);
      vreg
    | _ -> failwith "assign_vreg: expected destination to be register"
end

module Select = struct
  module G = Arm.Cfg
  module State = State

  let rec is_homogeneous_aggregate (fields : (string * Ast.typ) list) :
      (Ast.typ * int list) option =
    let exception Failed in
    try
      let rec visit_type float_typ base_offset acc = function
        | Ast.TInteger64 | TInteger32 | TInteger16 | TBoolean | TChar | TVoid
        | TFunction _ | TPointer _ ->
          raise Failed
        | TDouble ->
          if float_typ = None || float_typ = Some Ast.TDouble then
            (Some Ast.TDouble, base_offset :: acc)
          else raise Failed
        | TSingle ->
          if float_typ = None || float_typ = Some Ast.TSingle then
            (Some Ast.TSingle, base_offset :: acc)
          else raise Failed
        | TRecord fields ->
          List.fold_left
            (fun (float_typ, offsets) (field, typ) ->
              let base_offset =
                base_offset + Option.get (Ast.offsetof field fields)
              in
              visit_type float_typ base_offset offsets typ)
            (float_typ, acc) fields
        | TArray (typ, min_bound, max_bound) ->
          let typ_size = Ast.sizeof typ in
          let rec go i (float_typ, acc) =
            if i >= max_bound - min_bound then (float_typ, acc)
            else
              go (i + 1)
                (visit_type float_typ (base_offset + (typ_size * i)) acc typ)
          in
          go 0 (float_typ, acc)
      in
      let typ, offsets =
        List.fold_left
          (fun (float_typ, offsets) (field, typ) ->
            let base_offset = Option.get (Ast.offsetof field fields) in
            visit_type float_typ base_offset offsets typ)
          (None, []) fields
      in
      let num_offsets = List.length offsets in
      match typ with
      | Some typ when num_offsets >= 1 && num_offsets <= 4 ->
        Some (typ, List.rev offsets)
      | _ -> None
    with Failed -> None

  let rec reg_class_of_operand : Undag.Target.operand -> Target.reg_class =
    function
    | Undag.Target.Reg (typ, _) -> Target.reg_class_of_type typ
    | Label (typ, _, _) -> Target.reg_class_of_type typ
    | Instr instr ->
      let reg_class =
        fst
        @@ Undag.Target.fold_defs
             (fun acc op ->
               if reg_class_of_operand op = Float then (Target.Float, op)
               else (acc, op))
             Target.Int instr
      in
      reg_class
    | Const _ -> Int

  let rec width_of_operand = function
    | Undag.Target.Reg (typ, _) -> Ast.sizeof typ
    | Label (typ, _, _) -> Ast.sizeof typ
    | Instr instr ->
      fst
      @@ Undag.Target.fold_defs
           (fun acc op -> (max acc (width_of_operand op), op))
           0 instr
    | Const _ -> 8

  let call_conv ~on_stack { State.fresh_vreg; _ } width = function
    | Target.Int ->
      begin function
        | 0 -> Target.(Reg (constrained Regs.x0 (fresh_vreg Int width)))
        | 1 -> Target.(Reg (constrained Regs.x1 (fresh_vreg Int width)))
        | 2 -> Target.(Reg (constrained Regs.x2 (fresh_vreg Int width)))
        | 3 -> Target.(Reg (constrained Regs.x3 (fresh_vreg Int width)))
        | 4 -> Target.(Reg (constrained Regs.x4 (fresh_vreg Int width)))
        | 5 -> Target.(Reg (constrained Regs.x5 (fresh_vreg Int width)))
        | 6 -> Target.(Reg (constrained Regs.x6 (fresh_vreg Int width)))
        | 7 -> Target.(Reg (constrained Regs.x7 (fresh_vreg Int width)))
        | _ -> on_stack ()
      end
    | Target.Float ->
      begin function
        | 0 -> Target.(Reg (constrained Regs.d0 (fresh_vreg Float width)))
        | 1 -> Target.(Reg (constrained Regs.d1 (fresh_vreg Float width)))
        | 2 -> Target.(Reg (constrained Regs.d2 (fresh_vreg Float width)))
        | 3 -> Target.(Reg (constrained Regs.d3 (fresh_vreg Float width)))
        | 4 -> Target.(Reg (constrained Regs.d4 (fresh_vreg Float width)))
        | 5 -> Target.(Reg (constrained Regs.d5 (fresh_vreg Float width)))
        | 6 -> Target.(Reg (constrained Regs.d6 (fresh_vreg Float width)))
        | 7 -> Target.(Reg (constrained Regs.d7 (fresh_vreg Float width)))
        | _ -> on_stack ()
      end

  let call_stack_slot ~caller (state : State.t) frame_offset size () =
    let offset = !frame_offset in
    frame_offset := !frame_offset + size;
    if caller then begin
      state.stack_size <- state.stack_size + size;
      Target.StackSlot { relative_to_base = false; offset = Fun.const offset }
    end
    else
      Target.StackSlot
        { relative_to_base = false; offset = (fun size -> size + offset) }

  let ignore_stack () =
    Target.StackSlot { relative_to_base = true; offset = Fun.id }

  let reuse_instr tmp dest instr =
    instr
    |> Target.modify_uses (fun ~uses ~num_hidden ->
        (tmp :: uses, num_hidden + 1))
    |> Target.modify_defs (fun ~defs ~num_hidden ->
        (Target.reuse_op tmp dest :: defs, num_hidden))
  let ( @> ) i t = Cfg.Tail (Instruction i, t)

  let copy_value ~size ~dest ~src ~mk_tmp rest =
    let copy width offset rest =
      let tmp = Target.Reg (Target.Reg.lower_to_width width (mk_tmp ())) in
      Target.mov ~dest:tmp
        ~src:
          (MemAddr
             {
               base = src;
               index = src;
               scale = 0;
               displacement = offset;
               preindexed = false;
             })
      @> Target.mov
           ~dest:
             (MemAddr
                {
                  base = dest;
                  index = dest;
                  scale = 0;
                  displacement = offset;
                  preindexed = false;
                })
           ~src:tmp
      @> rest
    in
    let rec go offset acc =
      let remaining = size - offset in
      match remaining with
      | 0 -> acc
      | 1 -> go (offset + 1) (copy 1 offset acc)
      | 2 -> go (offset + 2) (copy 2 offset acc)
      | 4 -> go (offset + 4) (copy 4 offset acc)
      | n when n >= 8 -> go (offset + 8) (copy 8 offset acc)
      | n ->
        failwith @@ Format.asprintf "copy_value: invalid remaining size %d" n
    in
    go 0 rest

  let reuse_cond fresh src1_class src1_width src1 src2_class src2_width src2
      init k mk_instr =
    let open Target in
    let tmp1 = Reg (fresh src1_class src1_width) in
    let tmp2 = Reg (fresh src2_class src2_width) in
    let args, inject = init () in
    let setters =
      List.fold_right
        (fun (arg, tmp, dest) f t -> mk_instr arg tmp dest @> f t)
        args
        (fun t -> t)
    in
    mov ~dest:tmp1 ~src:src1 @> inject
    @@ reuse_instr tmp1 tmp2
         (match src1_class with
         | Int -> instr "cmp" ~defs:[] ~uses:[ src2 ]
         | Float -> instr "fcmp" ~defs:[] ~uses:[ src2 ])
    @> setters (k (List.map (fun (_, _, dest) -> dest) args))

  let pcopies clobber dests args rest =
    if List.length dests > 0 || clobber <> [] then
      Target.with_clobber_regs
        (clobber
        |> List.map (fun r -> Target.Physical r)
        |> Target.RegSet.of_list)
        (Target.pcopy ~dests ~srcs:args)
      @> rest
    else rest

  let load_label_or_reg (state : State.t) = function
    | Target.Reg reg -> (Fun.id, reg)
    | Target.Label _ as op ->
      let reg = state.fresh_vreg Int 8 in
      ( (fun rest -> Target.instr "adr" ~defs:[ Reg reg ] ~uses:[ op ] @> rest),
        reg )
    | _ -> failwith "load_label_or_reg: expected register or label"

  let rec select ({ State.fresh_vreg; mapping; _ } as state)
      (instruction : Undag.Target.instr) (k : Target.operand -> Cfg.tail) :
      Cfg.tail =
    let assign_vreg clz reg = Target.Reg (State.assign_vreg state clz reg) in
    let rec translate_operand :
        Undag.Target.operand -> (Target.operand -> 'a) -> 'a = function
      | Undag.Target.Instr src -> select state src
      | Undag.Target.Const i ->
        (* todo: load 64 bit integer immediates differently *)
        fun k -> k (Target.Imm (Int64.to_int i))
      | Undag.Target.Reg (_, r) ->
        fun k ->
          begin try k (NameHashtbl.find mapping r)
          with Not_found ->
            failwith
            @@ Format.asprintf
                 "Select_Arm: Register %a not found in mapping %a\n"
                 Normalize.Name.pp r
                 (NameHashtbl.pp ~pp_sep:Utils.pp_sep Normalize.Name.pp
                    Target.pp_operand)
                 mapping
          end
      | Undag.Target.Label (typ, l, args) ->
        fun k ->
          translate_operands args (fun args -> k (Target.label typ l args))
    and translate_operands l k =
      let rec go acc l k =
        match l with
        | x :: xs ->
          let* x = translate_operand x in
          go (x :: acc) xs k
        | [] -> k (List.rev acc)
      in
      go [] l k
    in
    match instruction with
    | Undag.Target.Assign ((Label _ as dest), src) ->
      let* dest = translate_operand dest in
      let* src = translate_operand src in
      let build_dest, dest' = load_label_or_reg state dest in
      let dest' =
        Target.MemAddr
          {
            base = dest';
            displacement = 0;
            scale = 0;
            index = dest';
            preindexed = false;
          }
      in
      build_dest @@ Target.mov ~dest:dest' ~src @> k dest
    | Undag.Target.Assign (dest, src) ->
      let open Target in
      let dest_class = reg_class_of_operand dest in
      let dest = assign_vreg dest_class dest in
      let* src = translate_operand src in
      mov ~dest ~src @> k dest
    | Undag.Target.Uop (_, Neg, _) ->
      failwith "Negation should have been transformed to subtraction"
    (* todo: could be done if we could statically check if a Not is for an integer or boolean *)
    (* | Undag.Target.Uop (dest, Not, src) ->
      let open Target in
      let dest = assign_vreg Int dest in
      let* src = translate_operand src in
      instr "eor" ~defs:[ reuse_op src dest ] ~uses:[ src; Imm 1 ] @> k dest *)
    | Undag.Target.Uop (dest, Not, src) ->
      let open Target in
      let src_width = width_of_operand src in
      let dest = assign_vreg Int dest in
      let tmp = Reg (fresh_vreg Int src_width) in
      let* src = translate_operand src in
      reuse_instr src tmp (instr "cmp" ~defs:[] ~uses:[ Imm 0 ])
      @> reuse_instr tmp dest (instr "cset" ~defs:[] ~uses:[ ConditionCode Eq ])
      @> k dest
    | Undag.Target.Bop (dest, bop, src1, src2) ->
      let open Target in
      let src1_class = reg_class_of_operand src1 in
      let src1_width = width_of_operand src1 in
      let src2_class = reg_class_of_operand src2 in
      let src2_width = width_of_operand src2 in
      let dest = assign_vreg src1_class dest in
      let* src1 = translate_operand src1 in
      let* src2 = translate_operand src2 in
      let mk_bop i = instr i ~defs:[ dest ] ~uses:[ src1; src2 ] @> k dest in
      let instr_of_cond code _arg tmp dest =
        reuse_instr tmp dest
          (instr "cset" ~defs:[] ~uses:[ ConditionCode code ])
      in
      let reuse_cond =
        reuse_cond fresh_vreg src1_class src1_width src1 src2_class src2_width
          src2
          (fun () ->
            let tmp = Reg (fresh_vreg Int src1_width) in
            let dest = Reg (fresh_vreg Int src1_width) in
            ([ (Imm 0, tmp, dest) ], fun t -> mov ~dest:tmp ~src:(Imm 0) @> t))
          (function
            | [ dest ] -> k dest
            | dests ->
              failwith
              @@ Format.asprintf
                   "reuse_cond: expected single destination, got: %a"
                   (Format.pp_print_list Target.pp_operand)
                   dests)
      in
      begin match (src1_class, bop) with
      | Int, Add -> mk_bop "add"
      | Float, Add -> mk_bop "fadd"
      | Int, Sub -> mk_bop "sub"
      | Float, Sub -> mk_bop "fsub"
      | Int, Mul -> mk_bop "mul"
      | Float, Mul -> mk_bop "fmul"
      | Int, Shl -> mk_bop "lsl"
      | Int, UShr -> mk_bop "lsr"
      | Int, SShr -> mk_bop "asr"
      | Int, Div -> mk_bop "sdiv" (* signed because we used idiv in X86 *)
      | Float, Div -> mk_bop "fdiv"
      | Int, Mod ->
        (* x2 = x0 / x1
           x2 = x0 - (x2 * x1) *)
        let tmp1 = Reg (state.fresh_vreg Int src1_width) in
        instr "sdiv" ~defs:[ tmp1 ] ~uses:[ src1; src2 ]
        @> instr "msub" ~defs:[ reuse_op tmp1 dest ] ~uses:[ tmp1; src2; src1 ]
        @> k dest
      | Float, Mod ->
        (* d2 = d0 / d1
           d2 = trunc(d2)
           d2 = d0 - (d2 * d1) *)
        let tmp1 = Reg (state.fresh_vreg Float src1_width) in
        let tmp2 = Reg (state.fresh_vreg Float src1_width) in
        instr "fdiv" ~defs:[ tmp1 ] ~uses:[ src1; src2 ]
        @> instr "frintz" ~defs:[ reuse_op tmp1 tmp2 ] ~uses:[ tmp1 ]
        @> instr "fmsub" ~defs:[ reuse_op tmp2 dest ] ~uses:[ tmp2; src2; src1 ]
        @> k dest
      | Int, Eq -> reuse_cond (instr_of_cond Eq)
      | Int, Neq -> reuse_cond (instr_of_cond Ne)
      | Int, Lt -> reuse_cond (instr_of_cond Lt)
      | Int, Le -> reuse_cond (instr_of_cond Le)
      | Int, Gt -> reuse_cond (instr_of_cond Gt)
      | Int, Ge -> reuse_cond (instr_of_cond Ge)
      | Int, And -> mk_bop "and"
      | Int, Or -> mk_bop "orr"
      | Float, op ->
        failwith
        @@ Format.asprintf "Floating point operator for %a not implemented yet"
             Ast.pp_bop op
      end
    | Undag.Target.Return ops ->
      let ops_classes = List.map reg_class_of_operand ops in
      let ops_widths = List.map width_of_operand ops in
      let ops_types = List.map Undag.typ_of_operand ops in
      let* ops = translate_operands ops in
      begin match
        List.combine
          (List.combine ops_types (List.combine ops_classes ops_widths))
          ops
      with
      | [] -> Cfg.Last (Cfg.Return (Target.return ~uses:[]))
      | [ ((op_typ, (op_class, op_width)), op) ] ->
        let op_reg =
          match op with
          | Reg reg -> reg
          | _ -> failwith "Expected struct return value to be register"
        in
        let copy_into_reg ~offset ~reg =
          Target.mov ~dest:reg
            ~src:
              (MemAddr
                 {
                   base = op_reg;
                   index = op_reg;
                   scale = 0;
                   displacement = offset;
                   preindexed = false;
                 })
        in
        begin match op_typ with
        | Ast.TPointer (TRecord fields) ->
          begin match is_homogeneous_aggregate fields with
          | Some (typ, offsets) ->
            let width = Ast.sizeof typ in
            let float_param_idx = ref 0 in
            let rec go uses = function
              | [] -> Cfg.Last (Cfg.Return (Target.return ~uses))
              | offset :: offsets ->
                let reg =
                  call_conv ~on_stack:ignore_stack state width Float
                    !float_param_idx
                in
                incr float_param_idx;
                copy_into_reg ~offset ~reg @> go (reg :: uses) offsets
            in
            go [] offsets
          | None ->
            let op_typ_size = Ast.sizeof (TRecord fields) in
            if op_typ_size > 16 then
              (* copy entire struct into the saved param slot *)
              copy_value ~size:op_typ_size
                ~dest:(Option.get state.struct_return_arg_slot) ~src:op_reg
                ~mk_tmp:(fun () -> state.fresh_vreg Int 8)
              @@ Cfg.Last (Cfg.Return (Target.return ~uses:[]))
            else if op_typ_size > 8 then (* copy memory into X0 and X1 *)
              let x0 =
                Target.(Reg (constrained Regs.x0 (fresh_vreg Int op_width)))
              in
              let x1 =
                Target.(Reg (constrained Regs.x1 (fresh_vreg Int op_width)))
              in
              copy_into_reg ~offset:0 ~reg:x0
              @> copy_into_reg ~offset:8 ~reg:x1
              @> Cfg.Last (Cfg.Return (Target.return ~uses:[ x0; x1 ]))
            else
              (* copy memory into X0 *)
              let x0 =
                Target.(Reg (constrained Regs.x0 (fresh_vreg Int op_width)))
              in
              copy_into_reg ~offset:0 ~reg:x0
              @> Cfg.Last (Cfg.Return (Target.return ~uses:[ x0 ]))
          end
        | _ ->
          let reg =
            call_conv ~on_stack:ignore_stack state op_width op_class 0
          in
          Target.pcopy ~dests:[ reg ] ~srcs:[ op ]
          @> Cfg.Last (Cfg.Return (Target.return ~uses:[ reg ]))
        end
      | _ -> failwith "can only return one thing currently"
      end
    | Undag.Target.Call (dest, f, args) ->
      let open Target in
      let dest_typ = Undag.typ_of_operand dest in
      let dest_typ_size =
        match dest_typ with
        | Ast.TPointer ((TRecord _ | TArray _) as typ) -> Ast.sizeof typ
        | typ -> Ast.sizeof typ
      in
      let dest_class = reg_class_of_operand dest in
      let dest_width = width_of_operand dest in
      let dest = assign_vreg (reg_class_of_operand dest) dest in
      let* f = translate_operand f in
      let frame_offset = ref 0 in
      let rec build_args ~int_dests ~int_args ~float_dests ~float_args
          ~int_param_idx ~float_param_idx k = function
        | (arg, arg') :: args ->
          let width = width_of_operand arg in
          begin match arg with
          | Undag.Target.Reg (Ast.TPointer (TRecord fields as typ), _)
          | Undag.Target.Label (Ast.TPointer (TRecord fields as typ), _, _) ->
            let handle_memory () =
              (* allocate the struct on the stack, copy the data over,
                 and then pass in a pointer to the data using the
                 calling convention (which may also make a stack slot) *)
              let typ_size = Ast.sizeof typ in
              (* round up size to a multiple of 8 *)
              let extended_typ_size = (typ_size + 7) land lnot 7 in
              (* add stack padding to align stack to a multiple of 8 or 16 *)
              let expected_alignment =
                let alignment = Ast.alignof typ in
                if alignment <= 8 then 8
                else if alignment >= 16 then 16
                else
                  failwith
                  @@ Format.asprintf "Unusual alignment for type %a: %d"
                       Ast.pp_typ typ alignment
              in
              state.stack_offset <-
                (state.stack_offset + (expected_alignment - 1))
                land lnot (expected_alignment - 1);
              state.stack_size <-
                (state.stack_size + (expected_alignment - 1))
                land lnot (expected_alignment - 1);
              let slot = state.new_stack_slot extended_typ_size in
              let slot_ptr = state.fresh_vreg Int 8 in
              let mk_tmp () = state.fresh_vreg Int 8 in
              let dest =
                call_conv
                  ~on_stack:
                    (call_stack_slot ~caller:true state frame_offset width)
                  state width Int int_param_idx
              in
              let k tail =
                let build_arg_reg, arg_reg = load_label_or_reg state arg' in
                build_arg_reg
                @@ instr "adr" ~defs:[ Reg slot_ptr ] ~uses:[ slot ]
                @> copy_value ~size:typ_size ~dest:slot_ptr ~src:arg_reg ~mk_tmp
                @@ k tail
              in
              build_args ~int_dests:(dest :: int_dests)
                ~int_args:(Reg slot_ptr :: int_args) ~float_dests ~float_args
                ~int_param_idx:(int_param_idx + 1) ~float_param_idx k args
            in
            let handle_regs ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx regs offsets =
              (* reg <- offset(arg') where offset starts at 0 and increments by 8 *)
              let build_arg_reg, arg_reg = load_label_or_reg state arg' in
              let k tail =
                let rec go = function
                  | (offset, reg) :: regs ->
                    Target.mov ~dest:reg
                      ~src:
                        (MemAddr
                           {
                             base = arg_reg;
                             index = arg_reg;
                             scale = 0;
                             displacement = offset;
                             preindexed = false;
                           })
                    @> go regs
                  | [] -> k tail
                in
                build_arg_reg (go (List.combine offsets regs))
              in
              build_args ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx k args
            in
            let arg_of_call_conv = function
              | Reg
                  (Virtual { reg_constr = { contents = UsePhysical phys }; _ })
                ->
                Reg (Physical phys)
              | _ -> Imm 0
            in
            begin match is_homogeneous_aggregate fields with
            | None ->
              let typ_size = Ast.sizeof typ in
              if typ_size > 16 then handle_memory ()
              else
                let chunks =
                  (typ_size / 8) + if typ_size mod 8 = 0 then 0 else 1
                in
                let offsets = List.init chunks (fun i -> i * 8) in
                let rec build_regs ~int_dests ~int_args ~int_param_idx acc =
                  function
                  | 0 -> (int_dests, int_args, int_param_idx, List.rev acc)
                  | n ->
                    let dest =
                      call_conv ~on_stack:ignore_stack state width Int
                        int_param_idx
                    in
                    let arg = arg_of_call_conv dest in
                    build_regs ~int_dests:(dest :: int_dests)
                      ~int_args:(arg :: int_args)
                      ~int_param_idx:(int_param_idx + 1) (dest :: acc) (n - 1)
                in
                let int_dests, int_args, int_param_idx, regs =
                  build_regs ~int_dests ~int_args ~int_param_idx [] chunks
                in
                (* Use ignore_stack so that new stack slots aren't created,
                 and we can check if we ran out of registers by seeing if
                 the result has any stack slots *)
                if
                  List.exists
                    (function
                      | StackSlot _ -> true
                      | _ -> false)
                    regs
                then handle_memory ()
                else
                  handle_regs ~int_dests ~int_args ~float_dests ~float_args
                    ~int_param_idx ~float_param_idx regs offsets
            | Some (typ, offsets) ->
              let width = Ast.sizeof typ in
              (* get registers for homogenous aggregate
                 if some are stack slots then handle memory *)
              let rec build_regs ~float_dests ~float_args ~float_param_idx acc =
                function
                | 0 -> (float_dests, float_args, float_param_idx, List.rev acc)
                | n ->
                  let dest =
                    Target.subst_reg_operand (Target.Reg.lower_to_width width)
                    @@ call_conv ~on_stack:ignore_stack state width Float
                         float_param_idx
                  in
                  let arg = arg_of_call_conv dest in
                  build_regs ~float_dests:(dest :: float_dests)
                    ~float_args:(arg :: float_args)
                    ~float_param_idx:(float_param_idx + 1) (dest :: acc) (n - 1)
              in
              let float_dests, float_args, float_param_idx, regs =
                build_regs ~float_dests ~float_args ~float_param_idx []
                  (List.length offsets)
              in
              (* Use ignore_stack so that new stack slots aren't created,
                 and we can check if we ran out of registers by seeing if
                 the result has any stack slots *)
              if
                List.exists
                  (function
                    | StackSlot _ -> true
                    | _ -> false)
                  regs
              then handle_memory ()
              else
                handle_regs ~int_dests ~int_args ~float_dests ~float_args
                  ~int_param_idx ~float_param_idx regs offsets
            end
          | _ ->
            let clz = reg_class_of_operand arg in
            begin match clz with
            | Int ->
              let dest =
                call_conv
                  ~on_stack:
                    (call_stack_slot ~caller:true state frame_offset width)
                  state width clz int_param_idx
              in
              build_args ~int_dests:(dest :: int_dests)
                ~int_args:(arg' :: int_args) ~float_dests ~float_args
                ~int_param_idx:(int_param_idx + 1) ~float_param_idx k args
            | Float ->
              let dest =
                call_conv
                  ~on_stack:
                    (call_stack_slot ~caller:true state frame_offset width)
                  state width clz float_param_idx
              in
              build_args ~int_dests ~int_args ~float_dests:(dest :: float_dests)
                ~float_args:(arg' :: float_args) ~int_param_idx
                ~float_param_idx:(float_param_idx + 1) k args
            end
          end
        | [] ->
          let build tail =
            k
              (pcopies Regs.int_caller_save int_dests int_args
                 (pcopies Regs.float_caller_save float_dests float_args tail))
          in
          (int_dests, float_dests, build)
      in
      let* args' = translate_operands args in
      (* if return value classification is in-memory,
         modify initial prelude to allocate struct space and
         adr the pointer to it and move it into r8 *)
      let slot, int_dests, int_args, prelude =
        match dest_typ with
        | Ast.TPointer (TRecord fields) ->
          begin match is_homogeneous_aggregate fields with
          | Some _ -> (None, [], [], fun t -> t)
          | None ->
            if dest_typ_size <= 16 then (None, [], [], fun t -> t)
            else
              let x8 =
                Target.Reg (constrained Regs.x8 (fresh_vreg Int dest_width))
              in
              let slot = state.new_stack_slot dest_typ_size in
              let slot_ptr = state.fresh_vreg Int 8 in
              ( Some slot,
                [ x8 ],
                [ Reg slot_ptr ],
                fun t -> instr "adr" ~defs:[ Reg slot_ptr ] ~uses:[ slot ] @> t
              )
          end
        | _ -> (None, [], [], fun t -> t)
      in
      let int_dests, float_dests, prelude =
        build_args ~int_dests ~int_args ~float_dests:[] ~float_args:[]
          ~int_param_idx:0 ~float_param_idx:0 prelude (List.combine args args')
      in
      let clobbered =
        let ints =
          List.map
            (fun r -> Reg (constrained r (fresh_vreg Int 8)))
            Regs.int_caller_save
        in
        let floats =
          List.map
            (fun r -> Reg (constrained r (fresh_vreg Float 8)))
            Regs.float_caller_save
        in
        ints @ floats
      in
      let find_reg phys =
        List.find
          (function
            | Reg (Virtual { reg_constr = { contents = UsePhysical r }; _ })
              when r = phys ->
              true
            | _ -> false)
          clobbered
      in
      let x0 = find_reg Regs.x0 in
      let d0 = find_reg Regs.d0 in
      let call =
        instr "bl" ~defs:[] ~uses:[ f ]
        |> Target.modify_uses (fun ~uses ~num_hidden ->
            ( int_dests @ float_dests @ uses,
              num_hidden + List.length int_dests + List.length float_dests ))
        |> Target.modify_defs (fun ~defs ~num_hidden ->
            (clobbered @ defs, num_hidden + List.length clobbered))
      in
      let mov_instr rest =
        if dest_width = 0 then rest
        else
          match dest_typ with
          | TPointer (TRecord fields) ->
            let dest_reg =
              match dest with
              | Reg reg -> reg
              | _ -> failwith "Expected destination of call to be a register"
            in
            let copy_into_slot ~offset ~reg rest =
              ( offset + 8,
                Target.mov
                  ~dest:
                    (MemAddr
                       {
                         base = dest_reg;
                         index = dest_reg;
                         scale = 0;
                         displacement = offset;
                         preindexed = false;
                       })
                  ~src:reg
                @> rest )
            in
            let take_reg regs =
              match !regs with
              | reg :: rest ->
                regs := rest;
                reg
              | [] -> failwith "take_reg: no more regs"
            in
            begin match is_homogeneous_aggregate fields with
            | Some (typ, offsets) ->
              (* for each offset, copy into V0, V1, V2, V3 *)
              let width = Ast.sizeof typ in
              let regs = ref [ Regs.d0; Regs.d1; Regs.d2; Regs.d3 ] in
              let go rest offset =
                let reg =
                  Target.subst_reg_operand
                    (Target.Reg.lower_to_width width)
                    (find_reg (take_reg regs))
                in
                snd @@ copy_into_slot ~offset ~reg rest
              in
              let slot = state.new_stack_slot dest_typ_size in
              instr "adr" ~defs:[ dest ] ~uses:[ slot ]
              @> List.fold_left go rest offsets
            | None ->
              if dest_typ_size > 16 then
                (* passed in memory so load the slot address into the destination *)
                (* use original slot allocated in prelude instead of making a new slot *)
                instr "adr" ~defs:[ dest ] ~uses:[ Option.get slot ] @> rest
              else if dest_typ_size > 8 then
                (* copy X0 and X1 *)
                let slot = state.new_stack_slot dest_typ_size in
                instr "adr" ~defs:[ dest ] ~uses:[ slot ]
                @> snd
                @@ List.fold_left
                     (fun (offset, rest) reg ->
                       copy_into_slot ~offset ~reg rest)
                     (0, rest)
                     [ find_reg Regs.x0; find_reg Regs.x1 ]
              else
                (* copy X0 *)
                let slot = state.new_stack_slot dest_typ_size in
                instr "adr" ~defs:[ dest ] ~uses:[ slot ]
                @> snd (copy_into_slot ~offset:0 ~reg:x0 rest)
            end
          | _ ->
            begin match dest_class with
            | Int -> Target.mov ~dest ~src:x0 @> rest
            | Float -> Target.mov ~dest ~src:d0 @> rest
            end
      in
      prelude @@ call @> mov_instr @@ k dest
    | Undag.Target.Goto (l, args) ->
      let* args = translate_operands args in
      Cfg.Last (Cfg.Branch (Target.goto l args, l))
    | Undag.Target.Cbranch (src1, src2, cond, l1, l1args, l2, l2args) ->
      let src1_class = reg_class_of_operand src1 in
      let src1_width = width_of_operand src1 in
      let src2_class = reg_class_of_operand src2 in
      let src2_width = width_of_operand src2 in
      let* src1 = translate_operand src1 in
      let* src2 = translate_operand src2 in
      let l1args_class = List.map reg_class_of_operand l1args in
      let l1args_width = List.map width_of_operand l1args in
      let* l1args = translate_operands l1args in
      let* l2args = translate_operands l2args in
      (* handle cbranches with the same label but different arguments *)
      if
        Cfg.equal_label l1 l2
        && not (List.equal Target.equal_operand l1args l2args)
      then
        let code =
          match cond with
          | Graph.Cond.LT -> Target.Lt
          | LE -> Le
          | GT -> Gt
          | GE -> Ge
          | EQ -> Eq
          | NE -> Ne
        in
        let instr_of_cond code arg tmp dest =
          match Target.(Option.map Reg.reg_class (destruct_reg dest)) with
          | Some Int ->
            Target.instr "csel" ~defs:[ dest ]
              ~uses:[ arg; tmp; Target.ConditionCode code ]
          | Some Float ->
            Target.instr "fcsel" ~defs:[ dest ]
              ~uses:[ arg; tmp; Target.ConditionCode code ]
          | None -> failwith "Unknown register class for conditional move"
        in
        reuse_cond fresh_vreg src1_class src1_width src1 src2_class src2_width
          src2
          (fun () ->
            let open Target in
            let args =
              List.map
                (fun (((arg1_class, arg1_width), arg1), arg2) ->
                  let dest = Reg (fresh_vreg arg1_class arg1_width) in
                  (arg1, arg2, dest))
                (List.combine
                   (List.combine
                      (List.combine l1args_class l1args_width)
                      l1args)
                   l2args)
            in
            (args, fun t -> t))
          (fun dests -> Cfg.Last (Cfg.Branch (Target.goto l1 dests, l1)))
          (instr_of_cond code)
      else
        Cfg.Last
          (Cfg.CBranch
             ( Target.cbranch ~args:[ src1; src2 ] cond l1 l1args l2 l2args,
               l1,
               l2 ))
    | Undag.Target.Alloca (dest, size) ->
      let open Target in
      let dest = assign_vreg Int dest in
      if state.curr_block <> X86.Cfg.entry_uid then begin
        state.frame_pointer <- Some (Physical Regs.x29);
        (* for dynamic allocas, you need to manually increase the stack *)
        instr "sub" ~defs:[ Reg (Physical Regs.sp) ]
          ~uses:[ Reg (Physical Regs.sp); Imm size ]
        @> mov ~dest ~src:(Reg (Physical Regs.sp))
        @> k dest
      end
      else
        (* alloca in entry block, so use it as a stack slot *)
        let slot = state.new_stack_slot size in
        instr "adr" ~defs:[ dest ] ~uses:[ slot ] @> k dest
    | Undag.Target.Load (dest, src) ->
      let dest = assign_vreg (reg_class_of_operand dest) dest in
      let* src = translate_operand src in
      begin match src with
      | Reg reg ->
        let src =
          Target.MemAddr
            {
              base = reg;
              displacement = 0;
              scale = 0;
              index = reg;
              preindexed = false;
            }
        in
        Target.mov ~dest ~src @> k dest
      | _ -> failwith "Select_Arm: expected source of load to be a register"
      end
    | Undag.Target.Store (dest, value) ->
      let* dest = translate_operand dest in
      let* value = translate_operand value in
      begin match dest with
      | Reg reg ->
        let dest =
          Target.MemAddr
            {
              base = reg;
              displacement = 0;
              scale = 0;
              index = reg;
              preindexed = false;
            }
        in
        Target.mov ~dest ~src:value @> k (Imm 0)
      | _ ->
        failwith "Select_Arm: expected destination of store to be a register"
      end
    | Undag.Target.GetElementPtr _ ->
      failwith "Select_Arm: GetElementPtr should have already been lowered"

  let entry state args ret =
    let open Target in
    let frame_offset = ref 16 in
    let rec build_args ~int_dests ~int_args ~float_dests ~float_args
        ~int_param_idx ~float_param_idx k = function
      | ((Ast.TPointer (TRecord fields as typ), _) as arg) :: rest ->
        let width = width_of_operand (Reg arg) in
        let handle_memory () =
          (* Pass the pointer of the caller's stack slot into a new register *)
          let src =
            call_conv
              ~on_stack:(call_stack_slot ~caller:false state frame_offset width)
              state width Int int_param_idx
          in
          let dest = Target.reg (State.assign_vreg state Int (Reg arg)) in
          build_args ~int_dests:(dest :: int_dests) ~int_args:(src :: int_args)
            ~float_dests ~float_args ~int_param_idx:(int_param_idx + 1)
            ~float_param_idx k rest
        in
        let handle_regs ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx regs offsets =
          (* Allocate a new stack slot, and copy the integer registers into the offsets *)
          let typ_size = Ast.sizeof typ in
          let slot = state.new_stack_slot typ_size in
          let slot_ptr = State.assign_vreg state Int (Reg arg) in
          let k tail =
            let rec go = function
              | (offset, op) :: rest ->
                G.Tail
                  ( G.Instruction
                      (Target.mov
                         ~dest:
                           (MemAddr
                              {
                                base = slot_ptr;
                                index = slot_ptr;
                                scale = 0;
                                displacement = offset;
                                preindexed = false;
                              })
                         ~src:op),
                    go rest )
              | [] -> k tail
            in
            instr "adr" ~defs:[ Reg slot_ptr ] ~uses:[ slot ]
            @> go (List.combine offsets regs)
          in
          build_args ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx k rest
        in
        begin match is_homogeneous_aggregate fields with
        | None ->
          let typ_size = Ast.sizeof typ in
          if typ_size > 16 then handle_memory ()
          else
            let chunks = (typ_size / 8) + if typ_size mod 8 = 0 then 0 else 1 in
            let offsets = List.init chunks (fun i -> i * 8) in
            let rec build_regs ~int_dests ~int_args ~int_param_idx acc =
              function
              | 0 ->
                let regs = List.rev acc in
                (* Use ignore_stack so that new stack slots aren't created,
                   and we can check if we ran out of registers by seeing if
                   the result has any stack slots *)
                if
                  List.exists
                    (function
                      | StackSlot _ -> true
                      | _ -> false)
                    regs
                then handle_memory ()
                else
                  handle_regs ~int_dests ~int_args ~float_dests ~float_args
                    ~int_param_idx ~float_param_idx regs offsets
              | n ->
                let arg =
                  call_conv ~on_stack:ignore_stack state width Int int_param_idx
                in
                let dest = Reg (state.fresh_vreg Int width) in
                build_regs ~int_dests:(dest :: int_dests)
                  ~int_args:(arg :: int_args) ~int_param_idx:(int_param_idx + 1)
                  (dest :: acc) (n - 1)
            in
            build_regs ~int_dests ~int_args ~int_param_idx [] chunks
        | Some (typ, offsets) ->
          let width = Ast.sizeof typ in
          (* get registers for homogenous aggregate
             if some are stack slots then handle memory *)
          let rec build_regs ~float_dests ~float_args ~float_param_idx acc =
            function
            | 0 ->
              let regs = List.rev acc in
              (* Use ignore_stack so that new stack slots aren't created,
                 and we can check if we ran out of registers by seeing if
                 the result has any stack slots *)
              if
                List.exists
                  (function
                    | StackSlot _ -> true
                    | _ -> false)
                  regs
              then handle_memory ()
              else
                handle_regs ~int_dests ~int_args ~float_dests ~float_args
                  ~int_param_idx ~float_param_idx regs offsets
            | n ->
              let arg =
                Target.subst_reg_operand (Target.Reg.lower_to_width width)
                @@ call_conv ~on_stack:ignore_stack state width Float
                     float_param_idx
              in
              let dest = Reg (state.fresh_vreg Float width) in
              build_regs ~float_dests:(dest :: float_dests)
                ~float_args:(arg :: float_args)
                ~float_param_idx:(float_param_idx + 1) (dest :: acc) (n - 1)
          in
          build_regs ~float_dests ~float_args ~float_param_idx []
            (List.length offsets)
        end
      | arg :: rest ->
        let width = width_of_operand (Reg arg) in
        let clz = reg_class_of_operand (Reg arg) in
        begin match clz with
        | Int ->
          let src =
            call_conv
              ~on_stack:(call_stack_slot ~caller:false state frame_offset width)
              state width clz int_param_idx
          in
          let dest = Target.reg (State.assign_vreg state clz (Reg arg)) in
          build_args ~int_dests:(dest :: int_dests) ~int_args:(src :: int_args)
            ~float_dests ~float_args ~int_param_idx:(int_param_idx + 1)
            ~float_param_idx k rest
        | Float ->
          let src =
            call_conv
              ~on_stack:(call_stack_slot ~caller:false state frame_offset width)
              state width clz float_param_idx
          in
          let dest = Target.reg (State.assign_vreg state clz (Reg arg)) in
          build_args ~int_dests ~int_args ~float_dests:(dest :: float_dests)
            ~float_args:(src :: float_args) ~int_param_idx
            ~float_param_idx:(float_param_idx + 1) k rest
        end
      | [] ->
        let k tail =
          pcopies [] int_dests int_args
            (pcopies [] float_dests float_args (k tail))
        in
        (int_args @ float_args, k)
    in
    (* check if struct return value is by memory *)
    let int_dests, int_args, k =
      match ret with
      | Some ((Ast.TPointer (TRecord fields as typ), _) as reg) ->
        let dest = State.assign_vreg state Int (Reg reg) in
        if
          Option.is_none (is_homogeneous_aggregate fields)
          && Ast.sizeof typ > 16
        then begin
          (* move x8 to a new reg and set it in the state struct *)
          let arg = constrained Regs.x8 (state.fresh_vreg Int 8) in
          state.struct_return_arg_slot <- Some dest;
          ([ Reg dest ], [ Reg arg ], Fun.id)
        end
        else
          (* for convenience, allocate a stack slot for the return
             record, even if it will be returned through registers
             todo: might be able to eliminate this and do all
             operations on registers directly *)
          let slot = state.new_stack_slot (Ast.sizeof typ) in
          ( [],
            [],
            fun tail -> instr "adr" ~defs:[ Reg dest ] ~uses:[ slot ] @> tail )
      | _ -> ([], [], Fun.id)
    in
    build_args ~int_dests ~int_args ~float_dests:[] ~float_args:[]
      ~int_param_idx:0 ~float_param_idx:0 k args
end

include Isa.Codegen (Target) (Arm.Cfg) (Select)

let%expect_test "Fibonacci code generation" =
  let cfg = Examples.fibonacci in
  let _, cfg =
    codegen_test_helper
      ~args:[ (TInteger64, "v") ]
      ~ret:(Some (TInteger64, ("fibonacci", 0)))
      (State.init ()) cfg
  in
  Format.printf "%a" Arm.Printer.pp_graph cfg;
  [%expect
    {|
      pcopy [(65any, 64(%x0))]
      b.le label2, label3, 65any, #1
    label1(local=false)(163any):
      pcopy [(164(%x0), 163any)]
      ret 164(%x0)
    label2(local=false)():
      mov 66any, 65any
      b label1(66any)
    label3(local=false)():
      sub 68any, 65any, #1
      pcopy [(69(%x0), 68any)]
      pcopy []
      bl 70(%x0), 71(%x1), 72(%x2), 73(%x3), 74(%x4), 75(%x5), 76(%x6), 77(%x7), 78(%x8), 79(%x9), 80(%x10), 81(%x11), 82(%x12), 83(%x13), 84(%x14), 85(%x15), 86(%x16), 87(%x17), 88(%x18), 89(%x30), 90f(%d0), 91f(%d1), 92f(%d2), 93f(%d3), 94f(%d4), 95f(%d5), 96f(%d6), 97f(%d7), 98f(%d16), 99f(%d17), 100f(%d18), 101f(%d19), 102f(%d20), 103f(%d21), 104f(%d22), 105f(%d23), 106f(%d24), 107f(%d25), 108f(%d26), 109f(%d27), 110f(%d28), 111f(%d29), 112f(%d30), 113f(%d31), 69(%x0), fibonacci
      mov 67any, 70(%x0)
      sub 115any, 65any, #2
      pcopy [(116(%x0), 115any)]
      pcopy []
      bl 117(%x0), 118(%x1), 119(%x2), 120(%x3), 121(%x4), 122(%x5), 123(%x6), 124(%x7), 125(%x8), 126(%x9), 127(%x10), 128(%x11), 129(%x12), 130(%x13), 131(%x14), 132(%x15), 133(%x16), 134(%x17), 135(%x18), 136(%x30), 137f(%d0), 138f(%d1), 139f(%d2), 140f(%d3), 141f(%d4), 142f(%d5), 143f(%d6), 144f(%d7), 145f(%d16), 146f(%d17), 147f(%d18), 148f(%d19), 149f(%d20), 150f(%d21), 151f(%d22), 152f(%d23), 153f(%d24), 154f(%d25), 155f(%d26), 156f(%d27), 157f(%d28), 158f(%d29), 159f(%d30), 160f(%d31), 116(%x0), fibonacci
      mov 114any, 117(%x0)
      add 162any, 67any, 114any
      mov 161any, 162any
      b label1(161any)
    |}]

let%expect_test "Nested loops code generation" =
  let cfg = Examples.nested_loops in
  let _, cfg = codegen_test_helper (State.init ()) cfg in
  Format.printf "%a" Arm.Printer.pp_graph cfg;
  [%expect
    {|
      mov 64any, #0
      b label6
    label1(local=false)():
      exit
    label2(local=false)(65any):
      b.lt label3, label1, 65any, #100
    label3(local=false)():
      mov 66any, 65any
      b label4(65any, 66any)
    label4(local=false)(67any, 68any):
      b.lt label5, label2(67any), 68any, #100
    label5(local=false)():
      add 70any, 67any, #1
      mov 69any, 70any
      add 72any, 68any, #1
      mov 71any, 72any
      b label4(69any, 71any)
    label6(local=false)():
      b label2(64any)
    |}]

let%expect_test "CBranch with both labels the same with different arguments" =
  let cfg = Examples.cbranch_same_label in
  let cfg = Undag.undag_graph cfg in
  let _, cfg = codegen_function ~args:[] ~ret:None (State.init ()) cfg in
  Format.printf "%a" Arm.Printer.pp_graph cfg;
  [%expect
    {|
      mov 64any, #3
      mov 65any, #2
      mov 66any, #1
      mov 67any, #0
      b label1
    label1(local=false)():
      mov 68any, 67any
      cmp 69(reuse=%68), 68any, 66any
      csel 70any, #1, 67any, eq
      csel 71any, 66any, #2, eq
      csel 72any, 65any, 64any, eq
      b label2(70any, 71any, 72any)
    label2(local=false)(73any, 74any, 75any):
      exit
    |}]
