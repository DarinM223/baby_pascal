open struct
  let int_registers =
    [
      ("rax", [ "al"; "ax"; "eax"; "rax" ]);
      ("rbx", [ "bl"; "bx"; "ebx"; "rbx" ]);
      ("rcx", [ "cl"; "cx"; "ecx"; "rcx" ]);
      ("rdx", [ "dl"; "dx"; "edx"; "rdx" ]);
      ("rsi", [ "sil"; "si"; "esi"; "rsi" ]);
      ("rdi", [ "dil"; "di"; "edi"; "rdi" ]);
      ("rbp", [ "bpl"; "bp"; "ebp"; "rbp" ]);
      ("rsp", [ "spl"; "sp"; "esp"; "rsp" ]);
      ("r8", [ "r8b"; "r8w"; "r8d"; "r8" ]);
      ("r9", [ "r9b"; "r9w"; "r9d"; "r9" ]);
      ("r10", [ "r10b"; "r10w"; "r10d"; "r10" ]);
      ("r11", [ "r11b"; "r11w"; "r11d"; "r11" ]);
      ("r12", [ "r12b"; "r12w"; "r12d"; "r12" ]);
      ("r13", [ "r13b"; "r13w"; "r13d"; "r13" ]);
      ("r14", [ "r14b"; "r14w"; "r14d"; "r14" ]);
      ("r15", [ "r15b"; "r15w"; "r15d"; "r15" ]);
    ]

  let lower_to_width (width, reg) =
    let width_index =
      match width with
      | 1 -> 0
      | 2 -> 1
      | 4 -> 2
      | 8 -> 3
      | _ ->
        invalid_arg
        @@ Format.sprintf "lower_to_width: unsupported width %d for reg %s"
             width reg
    in
    match List.assoc_opt reg int_registers with
    | Some aliases -> List.nth aliases width_index
    | _ -> reg
end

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
  type operand =
    | Imm of int
    | Reg of reg
    | MemAddr of {
        base : reg option;
        index : reg;
        scale : int;
        displacement : int;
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
    | Imm i -> Format.fprintf fmt "$%d" i
    | Reg r -> Format.fprintf fmt "%%%a" pp_reg r
    | MemAddr { displacement = 0; base = Some base; scale = 0; _ } ->
      Format.fprintf fmt "(%%%a)" pp_reg base
    | MemAddr { displacement; base = Some base; scale = 0; _ } ->
      Format.fprintf fmt "%d(%%%a)" displacement pp_reg base
    | MemAddr { displacement = 0; base; scale; index } ->
      Format.fprintf fmt "(%%%a,%%%a,%d)"
        (Format.pp_print_option pp_reg)
        base pp_reg index scale
    | MemAddr { displacement; base; index; scale } ->
      Format.fprintf fmt "%d(%%%a,%%%a,%d)" displacement
        (Format.pp_print_option pp_reg)
        base pp_reg index scale
    | StackSlot { relative_to_base; offset; _ } ->
      let offset = offset 0 in
      if relative_to_base then Format.fprintf fmt "%d(%%rbp)" offset
      else if offset < 0 then
        Format.fprintf fmt "($STACK_SIZE - %d)(%%rsp)" (abs offset)
      else Format.fprintf fmt "($STACK_SIZE + %d)(%%rsp)" offset
    | Label { label = l; args = []; _ } -> Format.fprintf fmt "%s" (snd l)
    | Label { label = l; args; _ } ->
      Format.fprintf fmt "%s(%a)" (snd l)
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
    | Label { label; args; typ; _ } -> Some (typ, label, args)
    | _ -> None
  let rec fold_reg_operand (f : 'a -> reg -> 'a * reg) (acc : 'a) = function
    | Reg r ->
      let acc, r = f acc r in
      (acc, Reg r)
    | MemAddr ({ base : reg option; index : reg; _ } as addr) ->
      let acc, base =
        Option.fold ~none:(acc, base)
          ~some:(fun r -> CCPair.map_snd Option.some (f acc r))
          base
      in
      let acc, index = f acc index in
      (acc, MemAddr { addr with base; index })
    | Label l ->
      let acc, args = List.fold_left_map (fold_reg_operand f) acc l.args in
      (acc, Label { l with args })
    | (Imm _ | StackSlot _) as op -> (acc, op)
  let rec subst_reg_operand subst_reg = function
    | Reg r -> Reg (subst_reg r)
    | MemAddr ({ base : reg option; index : reg; _ } as addr) ->
      MemAddr
        { addr with base = Option.map subst_reg base; index = subst_reg index }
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
    instr "jmp" ~defs:[] ~uses:[ Label { typ = Ast.TInteger64; label; args } ]
  let int_cond_mapping =
    Graph.Cond.
      [
        (LT, "jl"); (LE, "jle"); (GT, "jg"); (GE, "jge"); (EQ, "jz"); (NE, "jnz");
      ]

  (* Actually unsigned int condition mapping but float operands use it as well *)
  let float_cond_mapping =
    Graph.Cond.
      [
        (LT, "jb"); (LE, "jbe"); (GT, "ja"); (GE, "jae"); (EQ, "jz"); (NE, "jnz");
      ]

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
    let mapping = if is_float then float_cond_mapping else int_cond_mapping in
    let jmp = snd @@ List.find (fun (c, _) -> cond = c) mapping in
    instr jmp
      ~uses:
        (Label { typ; label = l1; args = l1args }
        :: Label { typ; label = l2; args = l2args }
        :: args)
      ~defs:[]
  let return ~uses = instr "ret" ~uses ~defs:[]
  let int_width instr = function
    | 1 -> instr ^ "b"
    | 2 -> instr ^ "w"
    | 4 -> instr ^ "l"
    | 8 -> instr ^ "q"
    | width ->
      invalid_arg @@ Format.asprintf "unsupported integer move width: %d" width
  let float_width instr = function
    | 4 -> instr ^ "ss"
    | 8 -> instr ^ "sd"
    | width ->
      invalid_arg
      @@ Format.asprintf "unsupported floating-point move width: %d" width

  let mov_with ~width ~reg_class ~dest ~src =
    let instr_name =
      match reg_class with
      | Float ->
        begin match width with
        | 4 -> "movss"
        | 8 -> "movsd"
        | 16 -> "movups"
        | width ->
          invalid_arg
          @@ Format.asprintf
               "unsupported floating-point move width: %d dest: %a src: %a"
               width pp_operand dest pp_operand src
        end
      | _ ->
        begin match width with
        | 1 -> "movb"
        | 2 -> "movw"
        | 4 -> "movl"
        | 8 -> "movq"
        | width ->
          invalid_arg
          @@ Format.asprintf
               "unsupported integer move width: %d dest: %a src: %a" width
               pp_operand dest pp_operand src
        end
    in
    let src =
      match src with
      | Reg reg -> Reg (Reg.lower_to_width width reg)
      | op -> op
    in
    instr instr_name ~defs:[ dest ] ~uses:[ src ]

  let mov ~dest ~src =
    let reg_class_of op =
      match destruct_reg op with
      | Some reg -> Some (Reg.reg_class reg)
      | None ->
        begin match destruct_label op with
        | Some ((Ast.TSingle | TDouble), _, _) -> Some Float
        | Some _ -> Some Int
        | _ -> None
        end
    in
    let get_width op =
      match destruct_reg op with
      | Some reg -> Some (Reg.width reg)
      | None ->
        begin match destruct_label op with
        | Some (typ, _, _) -> Some (Ast.sizeof typ)
        | None -> None
        end
    in
    let width =
      match (get_width dest, get_width src) with
      | None, Some width -> width
      | Some width, _ -> width
      | None, None -> 8
    in
    match destruct_label src with
    | Some (Ast.TPointer (TArray _ | TRecord _), _, _) ->
      instr "leaq" ~defs:[ dest ] ~uses:[ src ]
    | _ ->
      begin match (reg_class_of dest, reg_class_of src) with
      | Some Float, _ | _, Some Float ->
        mov_with ~reg_class:Float ~width ~dest ~src
      | _ -> mov_with ~reg_class:Int ~width ~dest ~src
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
  let rax = new_reg Target.Int "rax"
  let rbx = new_reg Target.Int "rbx"
  let rcx = new_reg Target.Int "rcx"
  let rdx = new_reg Target.Int "rdx"
  let rsi = new_reg Target.Int "rsi"
  let rdi = new_reg Target.Int "rdi"
  let rsp = new_reg Target.Int "rsp"
  let rbp = new_reg Target.Int "rbp"
  let r8 = new_reg Target.Int "r8"
  let r9 = new_reg Target.Int "r9"
  let r10 = new_reg Target.Int "r10"
  let r11 = new_reg Target.Int "r11"
  let r12 = new_reg Target.Int "r12"
  let r13 = new_reg Target.Int "r13"
  let r14 = new_reg Target.Int "r14"
  let r15 = new_reg Target.Int "r15"

  let xmm0 = new_reg Target.Float "xmm0"
  let xmm1 = new_reg Target.Float "xmm1"
  let xmm2 = new_reg Target.Float "xmm2"
  let xmm3 = new_reg Target.Float "xmm3"
  let xmm4 = new_reg Target.Float "xmm4"
  let xmm5 = new_reg Target.Float "xmm5"
  let xmm6 = new_reg Target.Float "xmm6"
  let xmm7 = new_reg Target.Float "xmm7"
  let xmm8 = new_reg Target.Float "xmm8"
  let xmm9 = new_reg Target.Float "xmm9"
  let xmm10 = new_reg Target.Float "xmm10"
  let xmm11 = new_reg Target.Float "xmm11"
  let xmm12 = new_reg Target.Float "xmm12"
  let xmm13 = new_reg Target.Float "xmm13"
  let xmm14 = new_reg Target.Float "xmm14"
  let xmm15 = new_reg Target.Float "xmm15"

  let start_virtual_counter = !counter

  let caller_save = [ rax; rcx; rdx; rsi; rdi; r8; r9; r10; r11 ]
  let callee_save = [ r12; r13; r14; r15; rbx; rsp; rbp ]
  let int_regs =
    [
      rax;
      rbx;
      rcx;
      rdx;
      rsi;
      rdi;
      rsp;
      rbp;
      r8;
      r9;
      r10;
      r11;
      r12;
      r13;
      r14;
      r15;
    ]
  let float_regs =
    [
      xmm0;
      xmm1;
      xmm2;
      xmm3;
      xmm4;
      xmm5;
      xmm6;
      xmm7;
      xmm8;
      xmm9;
      xmm10;
      xmm11;
      xmm12;
      xmm13;
      xmm14;
      xmm15;
    ]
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
      let pp_reg fmt reg = Target.pp_operand fmt (Reg reg) in
      Format.fprintf fmt "%a(local=%b)(%a):" pp_label l info.local
        (Format.pp_print_list ~pp_sep:Utils.pp_sep pp_reg)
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
      | Some reg -> Format.fprintf fmt "%d(%%%a)" (offset 0) Target.pp_reg reg
      | None -> Format.fprintf fmt "%d(%%rsp)" (offset stack_size)
      end
    | Target.StackSlot { offset; _ } ->
      Format.fprintf fmt "%d(%%rsp)" (offset stack_size)
    | Label { label; _ } -> Format.fprintf fmt "%s" (snd label)
    | op -> Target.pp_operand' pp_reg fmt op
  let pp_instr state fmt i =
    let pp_operands =
      Format.pp_print_list ~pp_sep:Utils.pp_sep (pp_operand state)
    in
    Format.fprintf fmt "%s %a" i.Target.instr pp_operands
      (List.filter
         (fun op -> not (Target.is_tombstone op))
         (CCList.drop i.hidden_uses i.uses @ CCList.drop i.hidden_defs i.defs))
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
  let call = "call"
  let ret = "ret"
  let cond_mapping = Target.int_cond_mapping
  let exit = "exit"
end
module SeqpcopyIntRequirements :
  Seqpcopy.Requirements with module Target = Target = struct
  module Target = Target
  let temp = Target.Reg (Target.Physical Regs.r10)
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
  let temp = Target.Reg (Target.Physical Regs.xmm10)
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
