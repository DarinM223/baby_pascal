open Arm

module IntSet = Utils.IntSet
module RegSet = Set.Make (Arm.Target.Reg)
module RegHashtbl = CCHashtbl.Make (Arm.Target.Reg)

(** aligns stack offset to multiple of 16 if a function is called *)
let align_to_16 called_function offset =
  if called_function && offset mod 16 <> 0 then offset + 8 else offset

let ( @> ) i t = Cfg.Tail (Instruction i, t)
let rec append_tail head = function
  | Cfg.Tail (i, tail) -> append_tail (Cfg.Head (head, i)) tail
  | Cfg.Last _ -> head
let rec prepend_head head tail =
  match head with
  | Cfg.Head (head, i) -> prepend_head head (Cfg.Tail (i, tail))
  | Cfg.First _ -> tail

let cleanup (state : Select_arm.State.t) (int_tmp1 : Target.physical_reg)
    (int_tmp2 : Target.physical_reg) (float_tmp1 : Target.physical_reg)
    (float_tmp2 : Target.physical_reg) (cfg : Cfg.graph) : Cfg.graph =
  let callee_save =
    RegSet.(
      union
        (of_list (List.map (fun p -> Target.Physical p) Regs.int_callee_save))
        (of_list (List.map (fun p -> Target.Physical p) Regs.float_callee_save)))
  in
  let used_callee_saves =
    RegHashtbl.create
      List.(length Regs.int_callee_save + length Regs.float_callee_save)
  in
  let called_function = ref false in
  let record_reg reg =
    if RegSet.mem reg callee_save && not (RegHashtbl.mem used_callee_saves reg)
    then RegHashtbl.add used_callee_saves reg (state.new_stack_slot 8)
  in
  let rec record_operand op =
    match Arm.Target.to_colored op with
    | Reg reg -> if not (Arm.Target.Reg.is_tombstone reg) then record_reg reg
    | MemAddr { base; index; _ } ->
      record_reg base;
      record_reg index
    | Label { args; _ } -> List.iter record_operand args
    | _ -> ()
  in
  let reg_class_of_operand = function
    | Target.Imm _ -> Target.Int
    | Reg reg -> Target.Reg.reg_class reg
    | Label { typ; _ } -> Target.reg_class_of_type typ
    | _ -> Int
  in
  let width_of_operand = function
    | Target.Reg reg -> Target.Reg.width reg
    | Label { typ; _ } -> Ast.sizeof typ
    | _ -> 8
  in
  let tmp1 op =
    let width = width_of_operand op in
    match reg_class_of_operand op with
    | Float -> Target.Reg.lower_to_width width (Physical float_tmp1)
    | Int -> Target.Reg.lower_to_width width (Physical int_tmp1)
  in
  let tmp2 op =
    let width = width_of_operand op in
    match reg_class_of_operand op with
    | Float -> Target.Reg.lower_to_width width (Physical float_tmp2)
    | Int -> Target.Reg.lower_to_width width (Physical int_tmp2)
  in
  (* loads and stores can't have sp as an operand so use temporaries in that case *)
  let load ~dest ~src =
    match dest with
    | Target.Reg (Physical phys) when Target.equal_physical_reg phys Arm.Regs.sp
      ->
      fun t ->
        let tmp = Target.Reg (tmp1 src) in
        Target.instr "ldr" ~defs:[ tmp ] ~uses:[ src ]
        @> Target.mov ~dest ~src:tmp @> t
    | _ ->
      begin match src with
      | Target.Label { typ = TPointer (TArray _ | TRecord _); _ } ->
        fun t -> Target.instr "adr" ~defs:[ dest ] ~uses:[ src ] @> t
      | _ -> fun t -> Target.instr "ldr" ~defs:[ dest ] ~uses:[ src ] @> t
      end
  in
  let store ~dest ~src =
    let move_to_tmp t =
      let tmp = Target.Reg (tmp1 src) in
      Target.mov ~dest:tmp ~src
      @> Target.instr "str" ~defs:[] ~uses:[ tmp; dest ]
      @> t
    in
    match src with
    | Target.Imm _ -> move_to_tmp
    | Target.Reg (Physical phys) when Target.equal_physical_reg phys Arm.Regs.sp
      ->
      move_to_tmp
    | Target.Label { typ = TPointer (TArray _ | TRecord _); _ } -> move_to_tmp
    | Target.MemAddr _ | Target.Label _ ->
      fun t ->
        let tmp = Target.Reg (tmp1 src) in
        Target.instr "ldr" ~defs:[ tmp ] ~uses:[ src ]
        @> Target.instr "str" ~defs:[] ~uses:[ tmp; dest ]
        @> t
    | _ -> fun t -> Target.instr "str" ~defs:[] ~uses:[ src; dest ] @> t
  in
  let aligned_stack_size =
    lazy begin
      let aligned = align_to_16 !called_function state.stack_size in
      state.stack_size <- aligned;
      aligned
    end
  in
  let restore tail =
    let aligned_stack_size = Lazy.force aligned_stack_size in
    let tail =
      Cfg.Tail
        ( Instruction
            (Target.instr "ldp"
               ~defs:[ Reg (Physical Regs.x29); Reg (Physical Regs.x30) ]
               ~uses:
                 [
                   MemAddr
                     {
                       base = Physical Regs.sp;
                       index = Physical Regs.sp;
                       scale = 0;
                       displacement = 0;
                       preindexed = false;
                     };
                   Imm 16;
                 ]),
          tail )
    in
    let tail =
      match state.frame_pointer with
      | Some fp ->
        Cfg.Tail
          ( Instruction (Target.mov ~dest:(Reg (Physical Regs.sp)) ~src:(Reg fp)),
            tail )
      | None ->
        if aligned_stack_size > 0 then
          Cfg.Tail
            ( Instruction
                (Target.instr "add" ~defs:[ Reg (Physical Regs.sp) ]
                   ~uses:[ Reg (Physical Regs.sp); Imm aligned_stack_size ]),
              tail )
        else tail
    in
    RegHashtbl.fold
      (fun reg slot -> load ~dest:(Reg reg) ~src:slot)
      used_callee_saves tail
  in
  let prelude head =
    let aligned_stack_size = Lazy.force aligned_stack_size in
    let head =
      Cfg.Head
        ( head,
          Instruction
            (Target.instr "stp" ~defs:[]
               ~uses:
                 [
                   Reg (Physical Regs.x29);
                   Reg (Physical Regs.x30);
                   MemAddr
                     {
                       base = Target.Physical Regs.sp;
                       index = Target.Physical Regs.sp;
                       scale = 0;
                       displacement = -16;
                       preindexed = true;
                     };
                 ]) )
    in
    let head =
      match state.frame_pointer with
      | Some fp ->
        Cfg.Head
          ( head,
            Instruction
              (Target.mov ~dest:(Reg fp) ~src:(Reg (Physical Regs.sp))) )
      | None -> head
    in
    let head =
      if aligned_stack_size > 0 then
        Cfg.Head
          ( head,
            Instruction
              (Target.instr "sub" ~defs:[ Reg (Physical Regs.sp) ]
                 ~uses:[ Reg (Physical Regs.sp); Imm aligned_stack_size ]) )
      else head
    in
    RegHashtbl.fold
      (fun reg slot head ->
        append_tail head (store ~dest:slot ~src:(Reg reg) (Cfg.Last Cfg.Exit)))
      used_callee_saves head
  in
  let lower_immediate_jump f = function
    | (Arm.Target.Imm _ as src), reg ->
      Logs.debug (fun m ->
          m "Post regalloc adding move for immediate jump arg: %a <- %a\n"
            Arm.Target.pp_reg reg Arm.Target.pp_operand src);
      fun tail ->
        Arm.Cfg.Tail
          (Instruction (Arm.Target.mov ~dest:(Arm.Target.Reg reg) ~src), f tail)
    | _ -> f
  in
  (* convert jump arguments that are immediates to moves *)
  let lower_jump_label ls f = function
    | Arm.Target.Label ({ label = l'; args; _ } as label)
      when List.exists (fun l -> X86.Target.equal_label l' l) ls ->
      let phis =
        match Arm.Cfg.(firstt (fst (fst (focus (idd (Some l')) cfg)))) with
        | Entry -> []
        | Label (_, info) -> info.args
      in
      let tail =
        List.fold_left lower_immediate_jump f (List.combine args phis)
      in
      (tail, Arm.Target.Label label)
    | op -> (f, op)
  in
  let go_block cfg block =
    let head, tail = Cfg.unzip block in
    let move_immediates_to_temps src1 src2 ~modify ~no_imms =
      begin match (src1, src2) with
      | (Target.Imm _ as src1), (Target.Imm _ as src2) ->
        let tmp1 = Target.Reg (tmp1 src1) in
        let tmp2 = Target.Reg (tmp2 src2) in
        Target.mov ~dest:tmp1 ~src:src1
        @> Target.mov ~dest:tmp2 ~src:src2
        @> modify tmp1 tmp2
      | (Imm _ as src1), src2 ->
        let tmp = Target.Reg (tmp1 src1) in
        Target.mov ~dest:tmp ~src:src1 @> modify tmp src2
      | src1, (Imm _ as src2) ->
        let tmp = Target.Reg (tmp1 src2) in
        Target.mov ~dest:tmp ~src:src2 @> modify src1 tmp
      | _ -> no_imms src1 src2
      end
    in
    let lower_cmp cmp tmp1 uses rest =
      begin match uses with
      | [ (Target.Label _ as op) ] ->
        let tmp2 = Target.Reg (tmp2 op) in
        load ~dest:tmp2 ~src:op
        @@ Target.instr cmp ~defs:[ tmp1 ] ~uses:[ tmp2 ]
        @> rest
      | _ -> Target.instr cmp ~defs:[ tmp1 ] ~uses @> rest
      end
    in
    let rec go_tail = function
      | Cfg.Tail (Instruction i, tail) ->
        begin match i with
        (* lower conditional moves with immediate source operand *)
        | {
         Target.instr = "csel";
         uses =
           (Imm _ as src1) :: src2 :: rest | src1 :: (Imm _ as src2) :: rest;
         _;
        } ->
          move_immediates_to_temps src1 src2
            ~modify:(fun src1 src2 ->
              { i with uses = src1 :: src2 :: rest } @> go_tail tail)
            ~no_imms:(fun _ _ ->
              failwith "cleanup_arm: this shouldn't with csel")
        (* lower mul and sdiv with immediate operands *)
        | {
         Target.instr = "mul" | "sdiv";
         defs = _;
         uses = src1 :: src2 :: rest;
         _;
        } ->
          move_immediates_to_temps src1 src2
            ~modify:(fun src1 src2 ->
              { i with uses = src1 :: src2 :: rest } @> go_tail tail)
            ~no_imms:(fun _ _ -> i @> go_tail tail)
        (* lower msub with immediate operands *)
        | {
         Target.instr = "msub";
         defs = _;
         uses = src1 :: src2 :: src3 :: rest;
         _;
        } ->
          move_immediates_to_temps src2 src3
            ~modify:(fun src2 src3 ->
              { i with uses = src1 :: src2 :: src3 :: rest } @> go_tail tail)
            ~no_imms:(fun _ _ -> i @> go_tail tail)
        (* lower moves with two memory operands *)
        | {
         Target.instr = "mov" | "fmov";
         defs = [ ((MemAddr _ | StackSlot _) as dest) ];
         uses = [ ((MemAddr _ | StackSlot _) as src) ];
         _;
        } ->
          let tmp = Target.Reg (tmp1 src) in
          Target.mov ~dest:tmp ~src @> Target.mov ~dest ~src:tmp @> go_tail tail
        (* lower move with destination memory operand into store *)
        | {
         Target.instr = "mov" | "fmov";
         defs = [ ((MemAddr _ | StackSlot _) as dest) ];
         uses = [ src ];
         _;
        } ->
          store ~dest ~src (go_tail tail)
        (* lower move with source memory operand into load *)
        | {
         Target.instr = "mov" | "fmov";
         defs = [ dest ];
         uses = [ ((MemAddr _ | StackSlot _) as src) ];
         _;
        } ->
          load ~dest ~src (go_tail tail)
        (* remove redundant moves *)
        | { Target.instr = "mov" | "fmov"; defs = [ dest ]; uses = [ src ]; _ }
          when Target.(equal_operand (to_colored dest) (to_colored src)) ->
          go_tail tail
        | { Target.instr = "adr"; _ } ->
          List.iter record_operand i.uses;
          List.iter record_operand i.defs;
          prepend_head (Cfg.Head (head, Instruction i)) (go_tail tail)
        | { Target.instr = "bl"; _ } ->
          called_function := true;
          List.iter record_operand i.uses;
          List.iter record_operand i.defs;
          prepend_head (Cfg.Head (head, Instruction i)) (go_tail tail)
        | _ ->
          List.iter record_operand i.uses;
          List.iter record_operand i.defs;
          let int_tmps = ref [ int_tmp1; int_tmp2 ] in
          let float_tmps = ref [ float_tmp1; float_tmp2 ] in
          let take_tmps ~width tmps =
            match !tmps with
            | tmp :: tmps' ->
              tmps := tmps';
              Target.Reg (Target.Reg.lower_to_width width (Physical tmp))
            | _ -> failwith "cleanup_arm: more than two memory operands as uses"
          in
          let head, i =
            Target.fold_uses
              (fun head -> function
                (* All memory operands as uses should be moved into temporaries *)
                | (StackSlot _ | MemAddr _) as src ->
                  let width = width_of_operand src in
                  let dest = take_tmps ~width int_tmps in
                  (append_tail head (load ~dest ~src (Last Exit)), dest)
                (* All label operands as uses should be moved into temporaries
                   Instructions that expect a label operand like "bl" should
                   be handled separately *)
                | Label _ as src ->
                  let width = width_of_operand src in
                  let dest =
                    match reg_class_of_operand src with
                    | Int -> take_tmps ~width int_tmps
                    | Float -> take_tmps ~width float_tmps
                  in
                  (append_tail head (load ~dest ~src (Last Exit)), dest)
                | op -> (head, op))
              (First Entry) i
          in
          prepend_head (Cfg.Head (head, Instruction i)) (go_tail tail)
        end
      (* lower cmp instructions into cmp + j* *)
      | Cfg.Last
          (CBranch
             ( ({ instr; uses = l :: _ :: first_use :: uses; defs; _ } as i),
               l1,
               l2 ))
        when reg_class_of_operand l = Float
             && List.exists (fun (_, i) -> i = instr) Target.int_cond_mapping ->
        List.iter record_operand (first_use :: uses);
        List.iter record_operand defs;
        let tail, _ =
          Arm.Target.fold_uses (lower_jump_label [ l1; l2 ]) Fun.id i
        in
        let tmp = Target.Reg (tmp1 first_use) in
        tail
        @@ Target.mov ~dest:tmp ~src:first_use
        @> lower_cmp "fcmp" tmp uses
        @@ Target.instr instr ~defs:[]
             ~uses:[ Label { typ = TDouble; label = l1; args = [] } ]
        @> Cfg.Last (Branch (Target.goto l2 [], l2))
      | Cfg.Last
          (CBranch
             ( ({ instr; uses = _ :: _ :: first_use :: uses; defs; _ } as i),
               l1,
               l2 ))
        when List.exists (fun (_, i) -> i = instr) Target.int_cond_mapping ->
        List.iter record_operand (first_use :: uses);
        List.iter record_operand defs;
        let tail, _ =
          Arm.Target.fold_uses (lower_jump_label [ l1; l2 ]) Fun.id i
        in
        let tmp = Target.Reg (tmp1 first_use) in
        tail
        @@ Target.mov ~dest:tmp ~src:first_use
        @> lower_cmp "cmp" tmp uses
        @@ Target.instr instr ~defs:[]
             ~uses:[ Label { typ = TInteger64; label = l1; args = [] } ]
        @> Cfg.Last (Branch (Target.goto l2 [], l2))
      | Cfg.Last (CBranch _) ->
        failwith "cleanup_arm: invalid conditional branch"
      | Cfg.Last (Branch (i, l)) ->
        List.iter record_operand i.uses;
        List.iter record_operand i.defs;
        let tail, i = Arm.Target.fold_uses (lower_jump_label [ l ]) Fun.id i in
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

let%expect_test "Add with memory operands gets lowered into loads" =
  let cfg =
    let open Arm.Cfg in
    let open Arm.Target in
    unfocus
    @@ instruction
         (instr "add"
            ~defs:[ Reg (Physical Arm.Regs.x0) ]
            ~uses:
              [
                StackSlot { relative_to_base = true; offset = (fun _ -> 10) };
                MemAddr
                  {
                    base = Physical Arm.Regs.x1;
                    index = Physical Arm.Regs.x1;
                    scale = 0;
                    displacement = 8;
                    preindexed = false;
                  };
              ])
    @@ focus_entry empty
  in
  let state = Select_arm.State.init () in
  let cfg = Arm.Regs.(cleanup state x10 x11 d20 d21 cfg) in
  Format.printf "%a" Arm.Printer.pp_graph cfg;
  [%expect
    {|
    stp x29, x30, [sp, -16]!
    ldr x10, [fp, 10]
    ldr x11, [x1, 8]
    add x0, x10, x11
    ldp x29, x30, [sp], #16
    exit
    |}]
