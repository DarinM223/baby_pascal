open X86

module IntSet = Utils.IntSet
module RegSet = Set.Make (X86.Target.Reg)
module RegHashtbl = CCHashtbl.Make (X86.Target.Reg)

(** aligns stack offset to multiple of 16 if a function is called *)
let align_to_16 called_function offset =
  (* (n + 15) & ~15 to round up to the next multiple of 16 *)
  if called_function then begin
    let offset' = (offset + 15) land lnot 15 in
    Logs.debug (fun m ->
        m "aligning stack initial offset: %d final offset: %d\n" offset offset');
    offset'
  end
  else offset

let cleanup (state : Select_x86.State.t) (tmp_int : Target.physical_reg)
    (tmp_float : Target.physical_reg) (cfg : Cfg.graph) : Cfg.graph =
  let callee_save =
    RegSet.of_list (List.map (fun p -> Target.Physical p) Regs.callee_save)
  in
  let used_callee_saves = RegHashtbl.create (List.length Regs.callee_save) in
  let called_function = ref false in
  let record_reg reg =
    if RegSet.mem reg callee_save && not (RegHashtbl.mem used_callee_saves reg)
    then
      let slot = state.new_stack_slot 8 in
      RegHashtbl.add used_callee_saves reg slot
  in
  let rec record_operand op =
    match X86.Target.to_colored op with
    | Reg reg -> if not (X86.Target.Reg.is_tombstone reg) then record_reg reg
    | MemAddr { base; index; _ } ->
      Option.iter record_reg base;
      record_reg index
    | Label { args; _ } -> List.iter record_operand args
    | _ -> ()
  in
  let aligned_stack_size =
    lazy begin
      let aligned =
        match state.frame_pointer with
        | Some _ ->
          (* In the frame pointer case, rbp is pushed, so stack is aligned to 16 *)
          align_to_16 !called_function state.stack_size
        | None ->
          (* the stack is already misaligned by 8 *)
          align_to_16 !called_function (state.stack_size + 8) - 8
      in
      state.stack_size <- aligned;
      aligned
    end
  in
  let restore tail =
    let aligned_stack_size = Lazy.force aligned_stack_size in
    let tail =
      match state.frame_pointer with
      | Some fp ->
        Cfg.Tail
          ( Instruction
              (Target.mov ~dest:(Reg (Physical Regs.rsp)) ~src:(Reg fp)),
            Cfg.Tail
              (Instruction (Target.instr "popq" ~defs:[] ~uses:[ Reg fp ]), tail)
          )
      | None ->
        if aligned_stack_size > 0 then
          Cfg.Tail
            ( Instruction
                (Target.instr "addq"
                   ~defs:[ Reg (Physical Regs.rsp) ]
                   ~uses:[ Imm aligned_stack_size ]),
              tail )
        else tail
    in
    RegHashtbl.fold
      (fun reg slot tail ->
        Cfg.Tail (Cfg.Instruction (Target.mov ~dest:(Reg reg) ~src:slot), tail))
      used_callee_saves tail
  in
  let prelude head =
    let aligned_stack_size = Lazy.force aligned_stack_size in
    let head =
      match state.frame_pointer with
      | Some fp ->
        Cfg.Head
          ( Cfg.Head
              ( head,
                Instruction (Target.instr "pushq" ~defs:[] ~uses:[ Reg fp ]) ),
            Instruction
              (Target.mov ~dest:(Reg fp) ~src:(Reg (Physical Regs.rsp))) )
      | None -> head
    in
    let head =
      if aligned_stack_size > 0 then
        Cfg.Head
          ( head,
            Instruction
              (Target.instr "subq"
                 ~defs:[ Reg (Physical Regs.rsp) ]
                 ~uses:[ Imm aligned_stack_size ]) )
      else head
    in
    RegHashtbl.fold
      (fun reg slot head ->
        Cfg.Head (head, Cfg.Instruction (Target.mov ~dest:slot ~src:(Reg reg))))
      used_callee_saves head
  in
  let lower_immediate_jump f = function
    | (X86.Target.Imm _ as src), reg ->
      Logs.debug (fun m ->
          m "Post regalloc adding move for immediate jump arg: %a <- %a\n"
            X86.Target.pp_reg reg X86.Target.pp_operand src);
      fun tail ->
        X86.Cfg.Tail
          (Instruction (X86.Target.mov ~dest:(X86.Target.Reg reg) ~src), f tail)
    | _ -> f
  in
  (* convert jump arguments that are immediates to moves *)
  let lower_jump_label ls f = function
    | X86.Target.Label ({ label = l'; args; _ } as label)
      when List.exists (fun l -> X86.Target.equal_label l' l) ls ->
      let phis =
        match X86.Cfg.(firstt (fst (fst (focus (idd (Some l')) cfg)))) with
        | Entry -> []
        | Label (_, info) -> info.args
      in
      let tail =
        List.fold_left lower_immediate_jump f (List.combine args phis)
      in
      (tail, X86.Target.Label label)
    | op -> (f, op)
  in
  let reg_class_of_operand = function
    | Target.Imm _ -> Target.Int
    | Reg reg -> Target.Reg.reg_class reg
    | Label { typ; _ } -> Target.reg_class_of_type typ
    | _ -> Int
  in
  let width_of_operand = function
    | Target.Reg reg -> Target.Reg.width reg
    | Target.Label { typ; _ } -> Ast.sizeof typ
    | _ -> 8
  in
  let tmp op =
    let width = width_of_operand op in
    match reg_class_of_operand op with
    | Int -> Target.Reg.lower_to_width width (Physical tmp_int)
    | Float -> Target.Reg.lower_to_width width (Physical tmp_float)
  in
  let go_block cfg block =
    let head, tail = Cfg.unzip block in
    let ( @> ) i t = Cfg.Tail (Instruction i, t) in
    let rec go_tail = function
      | Cfg.Tail (Instruction i, tail) ->
        begin match i with
        (* lower conditional moves with immediate source operand *)
        | {
         Target.instr =
           "cmove" | "cmovne" | "cmovge" | "cmovg" | "cmovle" | "cmovl";
         uses = [ (Imm _ as src) ];
         _;
        } ->
          let tmp = Target.Reg (tmp src) in
          Target.mov ~dest:tmp ~src @> { i with uses = [ tmp ] } @> go_tail tail
        (* lower moves with two memory operands *)
        | {
         Target.instr =
           "movq" | "movb" | "movw" | "movl" | "movsd" | "movss" | "movups";
         defs = [ ((MemAddr _ | StackSlot _ | Label _) as dest) ];
         uses = [ ((MemAddr _ | StackSlot _ | Label _) as src) ];
         _;
        } ->
          let tmp = Target.Reg (tmp src) in
          Target.mov ~dest:tmp ~src @> Target.mov ~dest ~src:tmp @> go_tail tail
        (* remove redundant moves *)
        | {
         Target.instr =
           "movq" | "movb" | "movw" | "movl" | "movsd" | "movss" | "movups";
         defs = [ dest ];
         uses = [ src ];
         _;
        }
          when Target.(equal_operand (to_colored dest) (to_colored src)) ->
          go_tail tail
        | _ ->
          if i.instr = "call" then called_function := true;
          List.iter record_operand i.uses;
          List.iter record_operand i.defs;
          i @> go_tail tail
        end
        (* lower cmp instructions into cmp + j* *)
      | Cfg.Last
          (CBranch
             ( ({ instr; uses = l :: _ :: first_use :: uses; defs; _ } as i),
               l1,
               l2 ))
        when reg_class_of_operand l = Float
             && List.exists (fun (_, i) -> i = instr) Target.float_cond_mapping
        ->
        List.iter record_operand (first_use :: uses);
        List.iter record_operand defs;
        let tail, _ = Target.fold_uses (lower_jump_label [ l1; l2 ]) Fun.id i in
        let tmp = Target.Reg (tmp first_use) in
        tail
        @@ Target.mov ~dest:tmp ~src:first_use
        @> Target.instr
             (Target.float_width "ucomis" (width_of_operand first_use))
             ~defs:[ tmp ] ~uses
        @> Target.instr instr ~defs:[]
             ~uses:[ Label { typ = TDouble; label = l1; args = [] } ]
        @> Cfg.Last (Branch (Target.goto l2 [], l2))
      | Cfg.Last
          (CBranch
             ( ({ instr; uses = l :: _ :: first_use :: uses; defs; _ } as i),
               l1,
               l2 ))
        when reg_class_of_operand l = Int
             && List.exists (fun (_, i) -> i = instr) Target.int_cond_mapping ->
        List.iter record_operand (first_use :: uses);
        List.iter record_operand defs;
        let tail, _ = Target.fold_uses (lower_jump_label [ l1; l2 ]) Fun.id i in
        let tmp = Target.Reg (tmp first_use) in
        tail
        @@ Target.mov ~dest:tmp ~src:first_use
        @> Target.instr
             (Target.int_width "cmp" (width_of_operand first_use))
             ~defs:[ tmp ] ~uses
        @> Target.instr instr ~defs:[]
             ~uses:[ Label { typ = TInteger64; label = l1; args = [] } ]
        @> Cfg.Last (Branch (Target.goto l2 [], l2))
      | Cfg.Last (CBranch _) as tail ->
        failwith
        @@ Format.asprintf "cleanup_x86: invalid conditional branch: %a"
             X86.Cfg.pp_tail tail
      | Cfg.Last (Branch (i, l)) ->
        List.iter record_operand i.uses;
        List.iter record_operand i.defs;
        let tail, i = Target.fold_uses (lower_jump_label [ l ]) Fun.id i in
        tail (Cfg.Last (Branch (i, l)))
      | Cfg.Last (Return i) ->
        List.iter record_operand i.uses;
        List.iter record_operand i.defs;
        restore (Cfg.Last (Return i))
      | Cfg.Last Exit -> restore (Cfg.Last Exit)
    in
    let tail = go_tail tail in
    Cfg.Blocks.insert (Cfg.zip (head, tail)) cfg
  in
  let rpo = Cfg.reverse_postorder_dfs cfg in
  let cfg = List.fold_left go_block Cfg.empty rpo in
  let (head, tail), rest = Cfg.focus_entry cfg in
  Cfg.unfocus ((prelude head, tail), rest)
