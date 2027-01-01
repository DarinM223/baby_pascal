open X86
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
      (* todo: handle structs with size < 16 *)
      let vreg = fresh_vreg clz (Ast.sizeof typ) in
      NameHashtbl.add mapping n (Reg vreg);
      vreg
    | _ -> failwith "assign_vreg: expected destination to be register"
end

module Select = struct
  module G = X86.Cfg
  module State = State

  type chunk_class =
    | NO_CLASS
    | INTEGER
    | SSE

  type classification =
    | Memory
    | Registers of chunk_class array

  let merge_classes = function
    | clz, NO_CLASS | NO_CLASS, clz -> clz
    | INTEGER, _ | _, INTEGER -> INTEGER
    | _ -> SSE

  (* Only supports unpacked structs and maximum float or integer size is 8 bytes.  *)
  let classify_struct fields =
    let rec classify_chunks size fields =
      let classes =
        Array.make ((size / 8) + if size mod 8 = 0 then 0 else 1) NO_CLASS
      in
      let merge_with offset clz =
        let i = offset / 8 in
        classes.(i) <- merge_classes (classes.(i), clz)
      in
      let rec visit_type offset = function
        | Ast.TInteger64 | TInteger32 | TInteger16 | TBoolean | TChar ->
          merge_with offset INTEGER
        | TSingle | TDouble -> merge_with offset SSE
        | TVoid -> failwith "Void type not supported inside structure"
        | TFunction (_, _) ->
          failwith "Function type stored by value in structure"
        | TPointer _ -> merge_with offset INTEGER
        | TRecord fields -> go offset fields fields
        | TArray (typ, min_bound, max_bound) ->
          let typ_size = Ast.sizeof typ in
          for i = 0 to max_bound - min_bound - 1 do
            visit_type (offset + (typ_size * i)) typ
          done
      and go base_offset fields = function
        | (field, typ) :: rest ->
          let offset = base_offset + Option.get (Ast.offsetof field fields) in
          visit_type offset typ;
          go base_offset fields rest
        | [] -> ()
      in
      go 0 fields fields;
      classes
    in
    let typ_size = Ast.(sizeof (TRecord fields)) in
    if typ_size > 16 then Memory
    else Registers (classify_chunks typ_size fields)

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

  let call_conv_return = function
    | Target.Int ->
      begin function
        | 0 -> Regs.rax
        | 1 -> Regs.rdi
        | _ ->
          failwith
            "call_conv_return: invalid number of integer return registers"
      end
    | Float ->
      begin function
        | 0 -> Regs.xmm0
        | 1 -> Regs.xmm1
        | _ ->
          failwith "call_conv_return: invalid number of float return registers"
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

  let call_conv ~on_stack { State.fresh_vreg; _ } width = function
    | Target.Int ->
      begin function
        | 0 -> Target.(Reg (constrained Regs.rdi (fresh_vreg Int width)))
        | 1 -> Target.(Reg (constrained Regs.rsi (fresh_vreg Int width)))
        | 2 -> Target.(Reg (constrained Regs.rdx (fresh_vreg Int width)))
        | 3 -> Target.(Reg (constrained Regs.rcx (fresh_vreg Int width)))
        | 4 -> Target.(Reg (constrained Regs.r8 (fresh_vreg Int width)))
        | 5 -> Target.(Reg (constrained Regs.r9 (fresh_vreg Int width)))
        | _ -> on_stack ()
      end
    | Target.Float ->
      begin function
        | 0 -> Target.(Reg (constrained Regs.xmm0 (fresh_vreg Float width)))
        | 1 -> Target.(Reg (constrained Regs.xmm1 (fresh_vreg Float width)))
        | 2 -> Target.(Reg (constrained Regs.xmm2 (fresh_vreg Float width)))
        | 3 -> Target.(Reg (constrained Regs.xmm3 (fresh_vreg Float width)))
        | 4 -> Target.(Reg (constrained Regs.xmm4 (fresh_vreg Float width)))
        | 5 -> Target.(Reg (constrained Regs.xmm5 (fresh_vreg Float width)))
        | 6 -> Target.(Reg (constrained Regs.xmm6 (fresh_vreg Float width)))
        | 7 -> Target.(Reg (constrained Regs.xmm7 (fresh_vreg Float width)))
        | _ -> on_stack ()
      end

  let reuse_instr tmp dest instr =
    instr
    |> Target.modify_uses (fun ~uses ~num_hidden ->
        (tmp :: uses, num_hidden + 1))
    |> Target.modify_defs (fun ~defs ~num_hidden ->
        (Target.reuse_op tmp dest :: defs, num_hidden))
  let ( @> ) i t = Cfg.Tail (Instruction i, t)

  let store_value ~dest_typ ~dest ~src ~offset =
    let dest_width, dest_reg_class =
      match dest_typ with
      | Ast.TPointer typ | TArray (typ, _, _) ->
        (Ast.sizeof typ, Target.reg_class_of_type typ)
      | typ -> (Ast.sizeof typ, Target.reg_class_of_type typ)
    in
    let dest =
      Target.MemAddr
        { base = Some dest; displacement = offset; scale = 0; index = dest }
    in
    Target.mov_with ~width:dest_width ~reg_class:dest_reg_class ~dest ~src

  let copy_value ~size ~dest ~src ~mk_tmp rest =
    let copy width offset rest =
      let tmp = Target.Reg (Target.Reg.lower_to_width width (mk_tmp ())) in
      Target.mov ~dest:tmp
        ~src:
          (MemAddr
             { base = Some src; index = src; scale = 0; displacement = offset })
      @> Target.mov
           ~dest:
             (MemAddr
                {
                  base = Some dest;
                  index = dest;
                  scale = 0;
                  displacement = offset;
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
         | Float -> instr "ucomisd" ~defs:[] ~uses:[ src2 ])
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
      ( (fun rest -> Target.instr "leaq" ~defs:[ Reg reg ] ~uses:[ op ] @> rest),
        reg )
    | op ->
      failwith
      @@ Format.asprintf "load_label_or_reg: expected register or label, got %a"
           Target.pp_operand op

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
                 "Select_X86: Register %a not found in mapping %a in \
                  instruction %a\n"
                 Normalize.Name.pp r
                 (NameHashtbl.pp ~pp_sep:Utils.pp_sep Normalize.Name.pp
                    Target.pp_operand)
                 mapping Undag.Target.pp_instr instruction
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
      let dest_typ = Undag.typ_of_operand dest in
      let* dest = translate_operand dest in
      let* src = translate_operand src in
      let build_dest, dest' = load_label_or_reg state dest in
      build_dest @@ store_value ~dest_typ ~dest:dest' ~src ~offset:0 @> k dest
    | Undag.Target.Assign (dest, src) ->
      let open Target in
      let dest_class = reg_class_of_operand dest in
      let dest = assign_vreg dest_class dest in
      let* src = translate_operand src in
      mov ~dest ~src @> k dest
    | Undag.Target.Uop (_, Neg, _) ->
      failwith "Negation should have been transformed to subtraction"
    | Undag.Target.Uop (dest, Not, src) ->
      let src_class = reg_class_of_operand src in
      let src_width = width_of_operand src in
      let open Target in
      let dest = assign_vreg src_class dest in
      let tmp = Reg (fresh_vreg src_class src_width) in
      let* src = translate_operand src in
      mov ~dest:tmp ~src:(Imm 0)
      @> instr "testq" ~defs:[] ~uses:[ src; src ]
      @> reuse_instr tmp dest (instr "setz" ~defs:[] ~uses:[])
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
      let reuse_bop i =
        let tmp = Reg (fresh_vreg src1_class src1_width) in
        mov ~dest:tmp ~src:src1
        @> reuse_instr tmp dest (instr i ~defs:[] ~uses:[ src2 ])
        @> k dest
      in
      let instr_of_cond i _arg tmp dest =
        reuse_instr tmp dest (instr i ~defs:[] ~uses:[])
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
      | Int, Add -> reuse_bop @@ int_width "add" src1_width
      | Float, Add -> reuse_bop @@ float_width "adds" src1_width
      | Int, Sub -> reuse_bop @@ int_width "sub" src1_width
      | Float, Sub -> reuse_bop @@ float_width "subs" src1_width
      | Int, Mul ->
        let tmp1 = Reg (constrained Regs.rax (fresh_vreg Int src1_width)) in
        let tmp2 = Reg (fresh_vreg Int src1_width) in
        let tmp3 = Reg (constrained Regs.rdx (fresh_vreg Int src1_width)) in
        let tmp4 = Reg (constrained Regs.rax (fresh_vreg Int src1_width)) in
        (* rax -> rdx:rax *)
        let mul =
          instr (int_width "imul" src1_width) ~defs:[] ~uses:[ tmp2 ]
          |> Target.modify_uses (fun ~uses ~num_hidden ->
              (tmp1 :: uses, num_hidden + 1))
          |> Target.modify_defs (fun ~defs ~num_hidden ->
              (tmp3 :: tmp4 :: defs, num_hidden + 2))
        in
        mov ~dest:tmp2 ~src:src2
        @> with_clobber_regs
             (RegSet.of_list Regs.[ Physical rax; Physical rdx ])
             (pcopy ~dests:[ tmp1 ] ~srcs:[ src1 ])
        @> mul @> mov ~dest ~src:tmp4 @> k dest
      | Float, Mul -> reuse_bop @@ float_width "muls" src1_width
      | Int, Shl -> reuse_bop @@ int_width "shl" src1_width
      | Int, UShr -> reuse_bop @@ int_width "shr" src1_width
      | Int, SShr -> reuse_bop @@ int_width "asr" src1_width
      | Int, (Div | Mod) ->
        let tmp1 = Reg (constrained Regs.rax (fresh_vreg Int src1_width)) in
        let tmp2 = Reg (fresh_vreg Int src1_width) in
        let tmp3 = Reg (constrained Regs.rdx (fresh_vreg Int src1_width)) in
        let tmp4 = Reg (constrained Regs.rax (fresh_vreg Int src1_width)) in
        let tmp5 = Reg (constrained Regs.rax (fresh_vreg Int src1_width)) in
        let tmp6 = Reg (constrained Regs.rdx (fresh_vreg Int src1_width)) in
        (* rax -> rdx:rax *)
        let cqto =
          instr "cqto" ~defs:[] ~uses:[]
          |> Target.modify_uses (fun ~uses ~num_hidden ->
              (tmp1 :: uses, num_hidden + 1))
          |> Target.modify_defs (fun ~defs ~num_hidden ->
              (tmp3 :: tmp4 :: defs, num_hidden + 2))
        in
        (* rdx:rax -> rax *)
        let div =
          instr (int_width "idiv" src1_width) ~defs:[] ~uses:[ tmp2 ]
          |> Target.modify_uses (fun ~uses ~num_hidden ->
              (tmp3 :: tmp4 :: uses, num_hidden + 2))
          |> Target.modify_defs (fun ~defs ~num_hidden ->
              (tmp5 :: tmp6 :: defs, num_hidden + 2))
        in
        (* Clobbers rax and rdx because of the cqto instruction *)
        mov ~dest:tmp2 ~src:src2
        @> with_clobber_regs
             (RegSet.of_list Regs.[ Physical rax; Physical rdx ])
             (pcopy ~dests:[ tmp1 ] ~srcs:[ src1 ])
        @> cqto @> div
        @> mov ~dest ~src:(if bop = Div then tmp5 else tmp6)
        @> k dest
      | Float, Div -> reuse_bop @@ float_width "divs" src1_width
      | Float, Mod ->
        (* given xmm0 = x, xmm1 = y:
           movaps  xmm2, xmm0    // Copy x to xmm2
           divss   xmm2, xmm1    // xmm2 = x / y
           roundss xmm2, xmm2, 3 // xmm2 = trunc(x / y) (Mode 3 = truncate)
           mulss   xmm2, xmm1    // xmm2 = trunc(x / y) * y
           subss   xmm0, xmm2    // xmm0 = x - (trunc(x / y) * y) *)
        let tmp0 = Reg (fresh_vreg Float src1_width) in
        let tmp1 = Reg (fresh_vreg Float src1_width) in
        let tmp2 = Reg (fresh_vreg Float src1_width) in
        let tmp3 = Reg (fresh_vreg Float src1_width) in
        let tmp4 = Reg (fresh_vreg Float src1_width) in
        instr (float_width "movap" src1_width) ~defs:[ tmp0 ] ~uses:[ src1 ]
        @> instr (float_width "movap" src1_width) ~defs:[ tmp1 ] ~uses:[ src1 ]
        @> reuse_instr tmp1 tmp2
             (instr (float_width "divs" src1_width) ~defs:[] ~uses:[ src2 ])
        @> instr
             (float_width "rounds" src1_width)
             ~defs:[ reuse_op tmp2 tmp3 ]
             ~uses:[ Imm 3; tmp2 ]
        @> reuse_instr tmp3 tmp4
             (instr (float_width "muls" src1_width) ~defs:[] ~uses:[ src2 ])
        @> reuse_instr tmp0 dest
             (instr (float_width "subs" src1_width) ~defs:[] ~uses:[ tmp4 ])
        @> k dest
      | Int, And ->
        (* todo: change to use bitwise and since we use that in value numbering *)
        let tmp = Reg (fresh_vreg Int src1_width) in
        mov ~dest:tmp ~src:src1
        @> instr (int_width "test" src1_width) ~defs:[] ~uses:[ tmp; tmp ]
        @> reuse_instr tmp dest
             (instr (int_width "cmovnz" src1_width) ~defs:[] ~uses:[ src2 ])
        @> k dest
      | Int, Or ->
        (* todo: change to use bitwise or since we use that in value numbering *)
        let tmp = Reg (fresh_vreg Int src1_width) in
        mov ~dest:tmp ~src:src1
        @> instr "testq" ~defs:[] ~uses:[ tmp; tmp ]
        @> reuse_instr tmp dest
             (instr (int_width "cmovz" src1_width) ~defs:[] ~uses:[ src2 ])
        @> k dest
      | Int, Eq -> reuse_cond (instr_of_cond "setz")
      | Int, Neq -> reuse_cond (instr_of_cond "setnz")
      | Int, Lt -> reuse_cond (instr_of_cond "setl")
      | Int, Le -> reuse_cond (instr_of_cond "setle")
      | Int, Gt -> reuse_cond (instr_of_cond "setg")
      | Int, Ge -> reuse_cond (instr_of_cond "setge")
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
        begin match op_typ with
        | Ast.TPointer (TRecord fields) ->
          let op_reg =
            match op with
            | Reg reg -> reg
            | _ -> failwith "Expected struct return value to be register"
          in
          begin match classify_struct fields with
          | Registers regs ->
            let int_param_idx = ref 0 in
            let float_param_idx = ref 0 in
            let rec copy_into_reg ~i ~reg uses =
              Target.mov ~dest:reg
                ~src:
                  (MemAddr
                     {
                       base = Some op_reg;
                       index = op_reg;
                       scale = 0;
                       displacement = i * 8;
                     })
              @> go (reg :: uses) (i + 1)
            and go uses i =
              if i >= Array.length regs then
                Cfg.Last (Cfg.Return (Target.return ~uses))
              else
                match regs.(i) with
                | INTEGER ->
                  let reg =
                    Target.(
                      Reg
                        (constrained
                           (call_conv_return Int !int_param_idx)
                           (fresh_vreg Int 8)))
                  in
                  incr int_param_idx;
                  copy_into_reg ~i ~reg uses
                | SSE ->
                  let reg =
                    Target.(
                      Reg
                        (constrained
                           (call_conv_return Float !float_param_idx)
                           (fresh_vreg Float 8)))
                  in
                  incr float_param_idx;
                  copy_into_reg ~i ~reg uses
                | NO_CLASS -> go uses (i + 1)
            in
            go [] 0
          | Memory ->
            (* copy entire struct into the saved param slot *)
            let return_struct_slot = Option.get state.struct_return_arg_slot in
            let rax =
              Target.(Reg (constrained Regs.rax (fresh_vreg Int op_width)))
            in
            copy_value ~size:(Ast.sizeof (TRecord fields))
              ~dest:return_struct_slot ~src:op_reg ~mk_tmp:(fun () ->
                state.fresh_vreg Int 8)
            @@ Target.pcopy ~dests:[ rax ] ~srcs:[ Reg return_struct_slot ]
            @> Cfg.Last (Cfg.Return (Target.return ~uses:[ rax ]))
          end
        | _ ->
          begin match op_class with
          | Int ->
            let rax =
              Target.(Reg (constrained Regs.rax (fresh_vreg Int op_width)))
            in
            Target.pcopy ~dests:[ rax ] ~srcs:[ op ]
            @> Cfg.Last (Cfg.Return (Target.return ~uses:[ rax ]))
          | Float ->
            let xmm0 =
              Target.(Reg (constrained Regs.xmm0 (fresh_vreg Float op_width)))
            in
            Target.pcopy ~dests:[ xmm0 ] ~srcs:[ op ]
            @> Cfg.Last (Cfg.Return (Target.return ~uses:[ xmm0 ]))
          end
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
      let dest = assign_vreg dest_class dest in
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
              let slot =
                call_stack_slot ~caller:true state frame_offset
                  extended_typ_size ()
              in
              let slot_ptr = state.fresh_vreg Int 8 in
              let mk_tmp () = state.fresh_vreg Int 8 in
              let k tail =
                let build_arg_reg, arg_reg = load_label_or_reg state arg' in
                build_arg_reg
                @@ instr "leaq" ~defs:[ Reg slot_ptr ] ~uses:[ slot ]
                @> copy_value ~size:typ_size ~dest:slot_ptr ~src:arg_reg ~mk_tmp
                @@ k tail
              in
              build_args ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx k args
            in
            let handle_regs ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx regs =
              (* reg <- offset(arg') where offset starts at 0 and increments by 8 *)
              let build_arg_reg, arg_reg = load_label_or_reg state arg' in
              let k tail =
                let rec go offset = function
                  | reg :: regs ->
                    Target.mov ~dest:reg
                      ~src:
                        (MemAddr
                           {
                             base = Some arg_reg;
                             index = arg_reg;
                             scale = 0;
                             displacement = offset;
                           })
                    @> go (offset + 8) regs
                  | [] -> k tail
                in
                build_arg_reg (go 0 regs)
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
            begin match classify_struct fields with
            | Registers chunks ->
              let chunks = Array.to_list chunks in
              let rec build_regs ~int_dests ~int_args ~float_dests ~float_args
                  ~int_param_idx ~float_param_idx acc = function
                | INTEGER :: rest ->
                  let dest =
                    call_conv ~on_stack:ignore_stack state width Int
                      int_param_idx
                  in
                  let arg = arg_of_call_conv dest in
                  build_regs ~int_dests:(dest :: int_dests)
                    ~int_args:(arg :: int_args) ~float_dests ~float_args
                    ~int_param_idx:(int_param_idx + 1) ~float_param_idx
                    (dest :: acc) rest
                | SSE :: rest ->
                  let dest =
                    call_conv ~on_stack:ignore_stack state width Float
                      float_param_idx
                  in
                  let arg = arg_of_call_conv dest in
                  build_regs ~int_dests ~int_args
                    ~float_dests:(dest :: float_dests)
                    ~float_args:(arg :: float_args) ~int_param_idx
                    ~float_param_idx:(float_param_idx + 1) (dest :: acc) rest
                | NO_CLASS :: rest ->
                  build_regs ~int_dests ~int_args ~float_dests ~float_args
                    ~int_param_idx ~float_param_idx acc rest
                | [] ->
                  let regs = List.rev acc in
                  (* Using ignore_stack so that new stack slots aren't created,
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
                      ~int_param_idx ~float_param_idx regs
              in
              build_regs ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx [] chunks
            | Memory -> handle_memory ()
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
              (pcopies Regs.caller_save int_dests int_args
                 (pcopies Regs.float_regs float_dests float_args tail))
          in
          (int_dests, float_dests, build)
      in
      let* args' = translate_operands args in
      (* if return value classification is in-memory, reserve rdi as an integer param index
         and modify initial prelude to allocate struct space and leaq the pointer to it and move
         it into rdi *)
      let int_param_idx, int_dests, int_args, prelude =
        match dest_typ with
        | Ast.TPointer (TRecord fields) ->
          begin match classify_struct fields with
          | Memory ->
            let rdi =
              call_conv
                ~on_stack:(call_stack_slot ~caller:true state frame_offset 8)
                state 8 Int 0
            in
            let slot = state.new_stack_slot dest_typ_size in
            let slot_ptr = state.fresh_vreg Int 8 in
            ( 1,
              [ rdi ],
              [ Reg slot_ptr ],
              fun t -> instr "leaq" ~defs:[ Reg slot_ptr ] ~uses:[ slot ] @> t
            )
          | Registers _ -> (0, [], [], fun t -> t)
          end
        | _ -> (0, [], [], fun t -> t)
      in
      let int_dests, float_dests, prelude =
        build_args ~int_dests ~int_args ~float_dests:[] ~float_args:[]
          ~int_param_idx ~float_param_idx:0 prelude (List.combine args args')
      in
      let clobbered =
        let ints =
          List.map
            (fun r -> Reg (constrained r (fresh_vreg Int 8)))
            Regs.caller_save
        in
        let floats =
          List.map
            (fun r -> Reg (constrained r (fresh_vreg Float 8)))
            Regs.float_regs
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
      let rax = find_reg Regs.rax in
      let xmm0 = find_reg Regs.xmm0 in
      let call =
        instr "call" ~defs:[] ~uses:[ f ]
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
            begin match classify_struct fields with
            | Registers regs ->
              let slot =
                state.new_stack_slot ((dest_typ_size + 7) land lnot 7)
              in
              let dest_reg =
                match dest with
                | Reg reg -> reg
                | _ -> failwith "Expected destination of call to be a register"
              in
              let copy_into_slot ~offset ~reg rest =
                let width = min 8 (dest_typ_size - offset) in
                let clz =
                  Target.Reg.reg_class (Option.get (Target.destruct_reg reg))
                in
                ( offset + 8,
                  Target.mov_with ~width ~reg_class:clz
                    ~dest:
                      (MemAddr
                         {
                           base = Some dest_reg;
                           index = dest_reg;
                           scale = 0;
                           displacement = offset;
                         })
                    ~src:reg
                  @> rest )
              in
              let int_param_idx = ref 0 in
              let float_param_idx = ref 0 in
              let build (offset, rest) = function
                | INTEGER ->
                  let reg = find_reg (call_conv_return Int !int_param_idx) in
                  incr int_param_idx;
                  copy_into_slot ~offset ~reg rest
                | SSE ->
                  let reg =
                    find_reg (call_conv_return Float !float_param_idx)
                  in
                  incr float_param_idx;
                  copy_into_slot ~offset ~reg rest
                | NO_CLASS -> (offset, rest)
              in
              instr "leaq" ~defs:[ dest ] ~uses:[ slot ]
              @> snd (Array.fold_left build (0, rest) regs)
            | Memory ->
              (* the pointer passed in rdi is copied to rax before the function returns *)
              Target.mov ~dest ~src:rax @> rest
            end
          | _ ->
            begin match dest_class with
            | Int -> Target.mov ~dest ~src:rax @> rest
            | Float -> Target.mov ~dest ~src:xmm0 @> rest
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
        let cmov arg1 _arg2 dest =
          match Target.(Option.map Reg.reg_class (destruct_reg dest)) with
          | Some Int ->
            Target.instr ~defs:[ dest ] ~uses:[ arg1 ]
              (match cond with
              | Graph.Cond.LT -> "cmovl"
              | LE -> "cmovle"
              | GT -> "cmovg"
              | GE -> "cmovge"
              | EQ -> "cmove"
              | NE -> "cmovne")
          | Some Float -> failwith "Float conditional moves not handled yet"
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
            ( args,
              List.fold_right
                (fun (_, arg2, dest) f t -> mov ~dest ~src:arg2 @> f t)
                args
                (fun t -> t) ))
          (fun dests -> Cfg.Last (Cfg.Branch (Target.goto l1 dests, l1)))
          cmov
      else
        Cfg.Last
          (Cfg.CBranch
             ( Target.cbranch ~args:[ src1; src2 ] cond l1 l1args l2 l2args,
               l1,
               l2 ))
    | Undag.Target.Alloca (dest, size) ->
      let open Target in
      let dest = assign_vreg Int dest in
      (* lea (use)slot, (def)reg *)
      if state.curr_block <> X86.Cfg.entry_uid then begin
        state.frame_pointer <- Some (Physical Regs.rbp);
        let rsp_address =
          MemAddr
            {
              base = Some (Physical Regs.rsp);
              index = Physical Regs.rsp;
              scale = 0;
              displacement = 0;
            }
        in
        (* for dynamic allocas, you need to manually increase the stack *)
        instr "subq" ~defs:[ Reg (Physical Regs.rsp) ] ~uses:[ Imm size ]
        @> instr "leaq" ~defs:[ dest ] ~uses:[ rsp_address ]
        @> k dest
      end
      else begin
        (* alloca in entry block, so use it as a stack slot *)
        let slot = state.new_stack_slot size in
        instr "leaq" ~defs:[ dest ] ~uses:[ slot ] @> k dest
      end
    | Undag.Target.Load (dest, src) ->
      let dest = assign_vreg (reg_class_of_operand dest) dest in
      let* src = translate_operand src in
      begin match src with
      | Reg reg ->
        let src =
          Target.MemAddr
            { base = Some reg; displacement = 0; scale = 0; index = reg }
        in
        Target.mov ~dest ~src @> k dest
      | _ -> failwith "Select_X86: expected source of load to be a register"
      end
    | Undag.Target.Store (dest, value) ->
      let dest_typ = Undag.typ_of_operand dest in
      let* dest = translate_operand dest in
      let* value = translate_operand value in
      begin match dest with
      | Reg reg ->
        store_value ~dest_typ ~dest:reg ~src:value ~offset:0 @> k (Imm 0)
      | _ ->
        failwith "Select_X86: expected destination of store to be a register"
      end
    | Undag.Target.GetElementPtr _ ->
      failwith "Select_X86: GetElementPtr should have already been lowered"

  let entry state args ret =
    let open Target in
    let frame_offset = ref 8 in
    let rec build_args ~int_dests ~int_args ~float_dests ~float_args
        ~int_param_idx ~float_param_idx k = function
      | ((Ast.TPointer (TRecord fields as typ), _) as arg) :: rest ->
        let width = width_of_operand (Reg arg) in
        let typ_size = Ast.sizeof typ in
        let handle_memory () =
          (* round up size to a multiple of 8 *)
          let extended_typ_size = (typ_size + 7) land lnot 7 in
          (* Pass the pointer of the caller's stack slot into a new register *)
          let slot =
            call_stack_slot ~caller:false state frame_offset extended_typ_size
              ()
          in
          let dest = Target.reg (State.assign_vreg state Int (Reg arg)) in
          let k tail = instr "leaq" ~defs:[ dest ] ~uses:[ slot ] @> k tail in
          build_args ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx k rest
        in
        let handle_regs ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx regs =
          (* Allocate a new stack slot, and copy the integer registers into the offsets *)
          let extended_typ_size = (typ_size + 7) land lnot 7 in
          let slot = state.new_stack_slot extended_typ_size in
          let slot_ptr = State.assign_vreg state Int (Reg arg) in
          let k tail =
            let rec go offset = function
              | op :: regs ->
                let width = min 8 (typ_size - offset) in
                let clz =
                  Target.Reg.reg_class (Option.get (Target.destruct_reg op))
                in
                G.Tail
                  ( G.Instruction
                      (Target.mov_with ~width ~reg_class:clz
                         ~dest:
                           (MemAddr
                              {
                                base = Some slot_ptr;
                                index = slot_ptr;
                                scale = 0;
                                displacement = offset;
                              })
                         ~src:op),
                    go (offset + 8) regs )
              | [] -> k tail
            in
            instr "leaq" ~defs:[ Reg slot_ptr ] ~uses:[ slot ] @> go 0 regs
          in
          build_args ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx k rest
        in
        begin match classify_struct fields with
        | Registers chunks ->
          let chunks = Array.to_list chunks in
          let rec build_regs ~int_dests ~int_args ~float_dests ~float_args
              ~int_param_idx ~float_param_idx acc = function
            | INTEGER :: rest ->
              let arg =
                call_conv ~on_stack:ignore_stack state width Int int_param_idx
              in
              let dest = Reg (state.fresh_vreg Int width) in
              build_regs ~int_dests:(dest :: int_dests)
                ~int_args:(arg :: int_args) ~float_dests ~float_args
                ~int_param_idx:(int_param_idx + 1) ~float_param_idx
                (dest :: acc) rest
            | SSE :: rest ->
              let arg =
                call_conv ~on_stack:ignore_stack state width Float
                  float_param_idx
              in
              let dest = Reg (state.fresh_vreg Float width) in
              build_regs ~int_dests ~int_args ~float_dests:(dest :: float_dests)
                ~float_args:(arg :: float_args) ~int_param_idx
                ~float_param_idx:(float_param_idx + 1) (dest :: acc) rest
            | NO_CLASS :: rest ->
              build_regs ~int_dests ~int_args ~float_dests ~float_args
                ~int_param_idx ~float_param_idx acc rest
            | [] ->
              let regs = List.rev acc in
              (* Using ignore_stack so that new stack slots aren't created,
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
                  ~int_param_idx ~float_param_idx regs
          in
          build_regs ~int_dests ~int_args ~float_dests ~float_args
            ~int_param_idx ~float_param_idx [] chunks
        | Memory -> handle_memory ()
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
    let int_dests, int_args, int_param_idx, k =
      match ret with
      | Some ((Ast.TPointer (TRecord fields as typ), _) as reg) ->
        let dest = State.assign_vreg state Int (Reg reg) in
        begin match classify_struct fields with
        | Memory ->
          (* move rdi to a new reg and set it in the state struct *)
          let arg = constrained Regs.rdi (state.fresh_vreg Int 8) in
          state.struct_return_arg_slot <- Some dest;
          ([ Reg dest ], [ Reg arg ], 1, Fun.id)
        | _ ->
          (* for convenience, allocate a stack slot for the return
             record, even if it will be returned through registers
             todo: might be able to eliminate this and do all
             operations on registers directly *)
          let slot = state.new_stack_slot (Ast.sizeof typ) in
          ( [],
            [],
            0,
            fun tail -> instr "leaq" ~defs:[ Reg dest ] ~uses:[ slot ] @> tail
          )
        end
      | _ -> ([], [], 0, Fun.id)
    in
    build_args ~int_dests ~int_args ~float_dests:[] ~float_args:[]
      ~int_param_idx ~float_param_idx:0 k args
end

include Isa.Codegen (Target) (X86.Cfg) (Select)

let%expect_test "Fibonacci code generation" =
  let cfg = Examples.fibonacci in
  let _, cfg =
    codegen_test_helper
      ~args:[ (TInteger64, "v") ]
      ~ret:(Some (TInteger64, ("fibonacci", 0)))
      (State.init ()) cfg
  in
  Format.printf "%a" X86.Printer.pp_graph cfg;
  [%expect
    {|
      pcopy [(%33any, %32(%rdi))]
      jle label2, label3, %33any, $1
    label1(local=false)(%96any):
      pcopy [(%97(%rax), %96any)]
      ret %97(%rax)
    label2(local=false)():
      movq %34any, %33any
      jmp label1(%34any)
    label3(local=false)():
      movq %37any, %33any
      subq %36(reuse=%37), %37any, $1
      pcopy [(%38(%rdi), %36(reuse=%37))]
      pcopy []
      call %39(%rax), %40(%rcx), %41(%rdx), %42(%rsi), %43(%rdi), %44(%r8), %45(%r9), %46(%r10), %47(%r11), %48f(%xmm0), %49f(%xmm1), %50f(%xmm2), %51f(%xmm3), %52f(%xmm4), %53f(%xmm5), %54f(%xmm6), %55f(%xmm7), %56f(%xmm8), %57f(%xmm9), %58f(%xmm10), %59f(%xmm11), %60f(%xmm12), %61f(%xmm13), %62f(%xmm14), %63f(%xmm15), %38(%rdi), fibonacci
      movq %35any, %39(%rax)
      movq %66any, %33any
      subq %65(reuse=%66), %66any, $2
      pcopy [(%67(%rdi), %65(reuse=%66))]
      pcopy []
      call %68(%rax), %69(%rcx), %70(%rdx), %71(%rsi), %72(%rdi), %73(%r8), %74(%r9), %75(%r10), %76(%r11), %77f(%xmm0), %78f(%xmm1), %79f(%xmm2), %80f(%xmm3), %81f(%xmm4), %82f(%xmm5), %83f(%xmm6), %84f(%xmm7), %85f(%xmm8), %86f(%xmm9), %87f(%xmm10), %88f(%xmm11), %89f(%xmm12), %90f(%xmm13), %91f(%xmm14), %92f(%xmm15), %67(%rdi), fibonacci
      movq %64any, %68(%rax)
      movq %95any, %35any
      addq %94(reuse=%95), %95any, %64any
      movq %93any, %94(reuse=%95)
      jmp label1(%93any)
    |}]

let%expect_test "Nested loops code generation" =
  let cfg = Examples.nested_loops in
  let _, cfg = codegen_test_helper (State.init ()) cfg in
  Format.printf "%a" X86.Printer.pp_graph cfg;
  [%expect
    {|
      movq %32any, $0
      jmp label6
    label1(local=false)():
      exit
    label2(local=false)(%33any):
      jl label3, label1, %33any, $100
    label3(local=false)():
      movq %34any, %33any
      jmp label4(%33any, %34any)
    label4(local=false)(%35any, %36any):
      jl label5, label2(%35any), %36any, $100
    label5(local=false)():
      movq %39any, %35any
      addq %38(reuse=%39), %39any, $1
      movq %37any, %38(reuse=%39)
      movq %42any, %36any
      addq %41(reuse=%42), %42any, $1
      movq %40any, %41(reuse=%42)
      jmp label4(%37any, %40any)
    label6(local=false)():
      jmp label2(%32any)
    |}]

let%expect_test "CBranch with both labels the same with different arguments" =
  let cfg = Examples.cbranch_same_label in
  let cfg = Undag.undag_graph cfg in
  let _, cfg = codegen_function ~args:[] ~ret:None (State.init ()) cfg in
  Format.printf "%a" X86.Printer.pp_graph cfg;
  [%expect
    {|
      movq %32any, $3
      movq %33any, $2
      movq %34any, $1
      movq %35any, $0
      jmp label1
    label1(local=false)():
      movq %36any, %35any
      movq %38any, %35any
      movq %39any, $2
      movq %40any, %32any
      cmp %37(reuse=%36), %36any, %34any
      cmove %38any, $1
      cmove %39any, %34any
      cmove %40any, %33any
      jmp label2(%38any, %39any, %40any)
    label2(local=false)(%41any, %42any, %43any):
      exit
  |}]
