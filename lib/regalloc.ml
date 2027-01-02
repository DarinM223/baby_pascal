module Make
    (Target : Isa.Target with type label = int * string)
    (G :
      Graph.S
        with type Target.label = Target.label
         and type Target.reg = Target.reg
         and type Target.instr = Target.instr)
    (State : Isa.State with module Target = Target)
    (Liveness : Spill.Liveness.S with module Target = Target and module G = G)
    (Dom :
      Dominator.S
        with type label = G.label
         and type position = int
         and type uid = G.uid)
    (Requirements : sig
      val matches : Target.reg -> bool
    end) =
struct
  module RegSet = Target.RegSet
  module RegMap = Target.RegMap

  module Weights = struct
    let use_factor = 1.
    let def_factor = 1.
    let neighbor_factor = 0.2
    let aff_should_be_same = 10_000.
    let aff_phi = 1.
  end

  type state = {
    select_state : State.t;
    regs : Target.reg array;
    num_vars : int;
    processed : bool array;
    block_execution_frequency : G.uid -> float;
    preferences : float array array;
    mutable reg_current_var : Target.virtual_reg option array;
    (* initially 0 *)
    mutable reg_current_pref : float array;
    mutable occupied : CCBV.t;
    saved_reg_current_var : Target.virtual_reg option array array;
    saved_reg_current_pref : float array array;
    saved_occupied : CCBV.t array;
    liveness : Liveness.t;
  }

  let pp_preferences regs fmt preferences =
    let open Format in
    pp_open_box fmt 0;
    pp_print_string fmt "[";
    for i = 0 to Array.length preferences - 1 do
      pp_print_int fmt i;
      pp_print_string fmt " -> ";
      pp_open_box fmt 0;
      pp_print_string fmt "[";
      for j = 0 to Array.length preferences.(i) - 1 do
        let reg = regs.(j) in
        let pref = preferences.(i).(j) in
        fprintf fmt "%a: %f" Target.pp_reg reg pref;
        if j <> Array.length preferences.(i) - 1 then pp_print_string fmt ", "
      done;
      pp_print_string fmt "]";
      pp_close_box fmt ();
      if i <> Array.length preferences - 1 then pp_print_string fmt ", "
    done;
    pp_print_string fmt "]";
    pp_close_box fmt ()

  let pad text =
    if String.length text < 3 then
      String.make (3 - String.length text) ' ' ^ text
    else text

  let pad_reg regs reg =
    match regs.(reg) with
    | Target.Physical phys -> pad (Target.show_physical_reg phys)
    | _ -> failwith "Not a physical register"

  let pp_regs fmt regs =
    let open Format in
    pp_print_string fmt "[";
    for r = 0 to Array.length regs - 1 do
      pp_print_string fmt (pad_reg regs r);
      if r <> Array.length regs - 1 then pp_print_string fmt ", "
    done;
    pp_print_string fmt "]"

  let in_green text = "\027[32m" ^ text ^ "\027[0m"

  let pp_cost ~assignment ~regs ~num_rows ~num_cols fmt cost =
    let open Format in
    let color_assignment r c text =
      match assignment with
      | Some assignment when assignment.(r) = c -> in_green text
      | _ -> text
    in
    pp_print_string fmt "    ";
    pp_regs fmt regs;
    pp_print_string fmt "\n";
    for r = 0 to num_rows - 1 do
      pp_print_string fmt (pad_reg regs r);
      pp_print_string fmt " [";
      for c = 0 to num_cols - 1 do
        let e = cost.((r * num_cols) + c) in
        pp_print_string fmt (color_assignment r c (pad (string_of_int e)));
        if c <> num_cols - 1 then pp_print_string fmt ", "
      done;
      pp_print_string fmt "]";
      pp_print_string fmt "\n"
    done

  let pp_assignment ~regs fmt assignment =
    for r = 0 to Array.length assignment - 1 do
      Format.fprintf fmt "%a <- %a\n" Target.pp_reg regs.(r) Target.pp_reg
        regs.(assignment.(r))
    done

  let find_reg_index regs reg : int =
    match CCArray.find_idx (Target.equal_reg reg) regs with
    | Some (index, _) -> index
    | None ->
      failwith
        (Format.asprintf "find_reg_index: couldn't find index for register %a"
           Target.pp_reg reg)

  let vreg_id = function
    | Target.Virtual vreg as reg when Requirements.matches reg -> Some vreg.id
    | _ -> None

  let load_block_state ?(copy = false) state pos =
    let copy_arr = if copy then Array.copy else fun a -> a in
    let copy_bits = if copy then CCBV.copy else fun a -> a in
    state.reg_current_var <- copy_arr state.saved_reg_current_var.(pos);
    state.reg_current_pref <- copy_arr state.saved_reg_current_pref.(pos);
    state.occupied <- copy_bits state.saved_occupied.(pos);
    for reg = 0 to Array.length state.reg_current_var - 1 do
      match state.reg_current_var.(reg) with
      | Some vreg when not (Target.equal_reg !(vreg.reg) state.regs.(reg)) ->
        vreg.reg := state.regs.(reg)
      | _ -> ()
    done

  let store_block_state state pos =
    state.saved_reg_current_var.(pos) <- state.reg_current_var;
    state.saved_reg_current_pref.(pos) <- state.reg_current_pref;
    state.saved_occupied.(pos) <- state.occupied

  exception NotColoredYet

  let get_block_reg state pos vreg =
    let exception Return of int in
    try
      for reg = 0 to Array.length state.saved_reg_current_var.(pos) - 1 do
        match state.saved_reg_current_var.(pos).(reg) with
        | Some vreg' when Target.equal_reg vreg (Target.Virtual vreg') ->
          raise (Return reg)
        | _ -> ()
      done;
      raise NotColoredYet
    with Return reg -> reg

  let get_register ?(don't_use_for_optimistic_moves = CCBV.empty ()) state uid
      var head : int * float * G.head =
    (* give preference bonus to ReuseOperand contraints *)
    begin match var with
    | Target.Virtual { reg_constr = { contents = ReuseOperand r }; _ } ->
      let weight = state.block_execution_frequency uid in
      let reg_index = find_reg_index state.regs !(r.reg) in
      state.preferences.(Target.index var).(reg_index) <-
        state.preferences.(Target.index var).(reg_index)
        +. (weight *. Weights.aff_should_be_same)
    | _ -> ()
    end;
    let preferences =
      state.preferences.(Target.index var)
      |> Array.mapi (fun i pref -> (i, pref))
    in
    Logs.debug (fun m ->
        m "Preferences for %a are: %a\n" Target.pp_reg var
          (pp_preferences state.regs)
          [| Array.map snd preferences |]);
    Logs.debug (fun m ->
        let pp_print_pair fmt (reg, var) =
          match var with
          | Some var ->
            Format.fprintf fmt "%a(%d)" Target.pp_reg reg var.Target.id
          | None -> Format.fprintf fmt "%a" Target.pp_reg reg
        in
        m "Occupied: %a\n"
          (Format.pp_print_list
             ~pp_sep:(fun fmt _ -> Format.fprintf fmt ", ")
             pp_print_pair)
          (List.map
             (fun r -> (state.regs.(r), state.reg_current_var.(r)))
             (CCBV.to_list state.occupied)));
    Array.sort
      (fun (_, pref1) (_, pref2) -> Float.compare pref1 pref2)
      preferences;
    let exception Reg of int * float * G.head in
    let exception Break of int * float in
    try
      for i = Array.length preferences - 1 downto 0 do
        let reg, pref = preferences.(i) in
        if not (CCBV.get state.occupied reg) then raise (Reg (reg, pref, head));
        let ovar = Option.get state.reg_current_var.(reg) in
        let preferences =
          Array.mapi (fun i pref -> (i, pref)) state.preferences.(ovar.id)
        in
        Array.sort
          (fun (_, pref1) (_, pref2) -> Float.compare pref1 pref2)
          preferences;
        try
          for i = Array.length preferences - 1 downto 0 do
            let oreg, opref = preferences.(i) in
            if
              (not (CCBV.get state.occupied oreg))
              && not (CCBV.get don't_use_for_optimistic_moves oreg)
            then raise (Break (oreg, opref -. state.reg_current_pref.(oreg)))
          done
        with Break (oreg, other_win) ->
          if i + 1 < Array.length preferences then
            let _, next_pref = preferences.(i + 1) in
            let win = next_pref -. pref in
            if win +. other_win > state.block_execution_frequency uid then begin
              Logs.debug (fun m ->
                  m "Adding move from %a to %a" Target.pp_reg state.regs.(reg)
                    Target.pp_reg state.regs.(oreg));
              (* modify occupied, reg_current_var and reg_current_pref for optimistic move *)
              ovar.reg := state.regs.(oreg);
              CCBV.set state.occupied oreg;
              CCBV.reset state.occupied reg;
              state.reg_current_var.(oreg) <- Some ovar;
              state.reg_current_var.(reg) <- None;
              state.reg_current_pref.(oreg) <- next_pref;
              state.reg_current_pref.(reg) <- 0.;
              let mov =
                Target.mov
                  ~dest:(Target.reg state.regs.(oreg))
                  ~src:(Target.reg state.regs.(reg))
              in
              let head = G.Head (head, Instruction mov) in
              raise (Reg (reg, pref, head))
            end
      done;
      failwith "get_register: couldn't find non-occupied register"
    with Reg (reg, pref, head) ->
      Logs.debug (fun m -> m "Found reg: %a\n" Target.pp_reg state.regs.(reg));
      (reg, pref, head)

  let dies state uid a instr_num =
    match state.liveness.dies uid a with
    | Some num when num <= instr_num -> true
    | _ -> false

  let swap_regs state src dest =
    begin match state.reg_current_var.(src) with
    | Some src_vreg -> src_vreg.reg := state.regs.(dest)
    | _ -> ()
    end;
    begin match state.reg_current_var.(dest) with
    | Some dest_vreg -> dest_vreg.reg := state.regs.(src)
    | _ -> ()
    end;
    let tmp = CCBV.get state.occupied src in
    CCBV.set_bool state.occupied src (CCBV.get state.occupied dest);
    CCBV.set_bool state.occupied dest tmp;
    let tmp = state.reg_current_var.(src) in
    state.reg_current_var.(src) <- state.reg_current_var.(dest);
    state.reg_current_var.(dest) <- tmp;
    let tmp = state.reg_current_pref.(src) in
    state.reg_current_pref.(src) <- state.reg_current_pref.(dest);
    state.reg_current_pref.(dest) <- tmp

  let permute_values ?(permute_dead_regs = false) state
      (permutation : int array) (head : G.head) =
    Logs.debug (fun m ->
        m "Permute values permutation %s occupied: %a\n"
          ([%show: int array] permutation)
          (Format.pp_print_list
             ~pp_sep:(fun fmt _ -> Format.fprintf fmt ", ")
             Target.pp_reg)
          (List.map (fun r -> state.regs.(r)) (CCBV.to_list state.occupied)));
    let num_regs = Array.length state.regs in
    let num_used = Array.make num_regs 0 in
    for r = 0 to num_regs - 1 do
      let old_reg = permutation.(r) in
      if permute_dead_regs || CCBV.get state.occupied old_reg then
        num_used.(old_reg) <- num_used.(old_reg) + 1
      else permutation.(r) <- r (* source register is not live, do nothing *)
    done;
    let r = ref 0 in
    let srcs = CCVector.create () in
    let dests = CCVector.create () in
    (* create initial parallel copy *)
    while !r < num_regs do
      let old_reg = permutation.(!r) in
      (* copy isn't possible if destination register is still used *)
      if old_reg = !r || num_used.(!r) > 0 then incr r
      else begin
        begin match state.reg_current_var.(old_reg) with
        | Some vreg -> vreg.reg := state.regs.(!r)
        | _ -> ()
        end;
        (* copy source to destination (copy not move) *)
        CCBV.set state.occupied !r;
        state.reg_current_var.(!r) <- state.reg_current_var.(old_reg);
        state.reg_current_pref.(!r) <- state.reg_current_pref.(old_reg);
        CCVector.push srcs (Target.reg state.regs.(old_reg));
        CCVector.push dests (Target.reg state.regs.(!r));
        permutation.(!r) <- !r;
        num_used.(old_reg) <- num_used.(old_reg) - 1;
        (* if source register no longer used, remove it from occupied *)
        if num_used.(old_reg) = 0 then begin
          CCBV.reset state.occupied old_reg;
          state.reg_current_var.(old_reg) <- None;
          state.reg_current_pref.(old_reg) <- 0.
        end;
        if old_reg < !r && num_used.(old_reg) = 0 then r := old_reg else incr r
      end
    done;
    let head =
      if CCVector.length dests > 0 then
        G.Head
          ( head,
            Instruction
              (Target.pcopy ~dests:(CCVector.to_list dests)
                 ~srcs:(CCVector.to_list srcs)) )
      else head
    in
    (* resolve remaining cycles with permutation instructions *)
    r := 0;
    let head = ref head in
    while !r < num_regs do
      let old_reg = permutation.(!r) in
      if old_reg = !r then incr r
      else begin
        let r' = permutation.(old_reg) in
        swap_regs state old_reg r';
        Logs.debug (fun m ->
            m "Swapping %a with %a\n" Target.pp_reg state.regs.(old_reg)
              Target.pp_reg state.regs.(r'));
        head :=
          G.Head
            ( !head,
              Instruction
                Target.(
                  pcopy
                    ~dests:[ reg state.regs.(r'); reg state.regs.(old_reg) ]
                    ~srcs:[ reg state.regs.(old_reg); reg state.regs.(r') ]) );
        permutation.(old_reg) <- old_reg;
        permutation.(!r) <- r'
      end
    done;
    Logs.debug (fun m ->
        m "After Permute values occupied: %a\n"
          (Format.pp_print_list
             ~pp_sep:(fun fmt _ -> Format.fprintf fmt ", ")
             Target.pp_reg)
          (List.map (fun r -> state.regs.(r)) (CCBV.to_list state.occupied)));
    !head

  module type EnforceConstraints = sig
    val live_through_regs : CCBV.t
    (** Registers that are currently being occupied by values that live through
        the instruction occupied regs - regs that die at the instruction *)

    val constrained_def_regs : CCBV.t
    (** Registers that are constrained in parallel copy definitions without a
        corresponding use. These registers will be clobbered after the
        instruction, similarly to caller-save registers after a call. *)

    val need_reassignment : bool
    (** True if a parallel copy shuffling the registers to fit the constraints
        is necessary *)
  end

  let matches_operand op =
    fst
    @@ Target.fold_reg_operand
         (fun acc reg -> (acc && Requirements.matches reg, reg))
         true op

  let iter_use_defs ~k_pair_both_regs ?(k_pair_use_reg = fun _ -> ())
      ?(k_pair_def_reg = fun _ -> ()) ?(k_pair_no_reg = fun _ -> ())
      ?(k_def_only = fun _ -> ()) instr =
    let rec go = function
      | use :: uses, def :: defs ->
        begin match (Target.destruct_reg use, Target.destruct_reg def) with
        | Some use, Some def -> k_pair_both_regs (use, def)
        | Some use, None -> k_pair_use_reg (use, def)
        | None, Some def -> k_pair_def_reg (use, def)
        | None, None -> k_pair_no_reg (use, def)
        end;
        go (uses, defs)
      | [], def :: defs ->
        begin match Target.destruct_reg def with
        | Some def -> k_def_only def
        | None -> ()
        end;
        go ([], defs)
      | _, [] -> ()
    in
    go
      ( List.filter matches_operand (Target.srcs instr),
        List.filter matches_operand (Target.dests instr) )

  let iter_of_fold fold f instr =
    fst
    @@ fold
         (fun () reg ->
           if Requirements.matches reg then f reg;
           ((), reg))
         () instr

  let enforce_constraints_state state uid instr_num instr =
    let num_regs = Array.length state.regs in
    (* Registers that are currently being occupied by values
       that live through the instruction
       occupied regs - regs that die at the instruction *)
    let live_through_regs = CCBV.copy state.occupied in
    let constrained_def_regs = CCBV.create ~size:num_regs false in
    let need_reassignment = ref false in
    let remove_constrained_use_live_throughs = function
      | (Target.Virtual a' as a), _ when dies state uid a instr_num ->
        let reg = find_reg_index state.regs !(a'.reg) in
        Logs.debug (fun m ->
            m "Removing %a from live throughs\n" Target.pp_reg state.regs.(reg));
        CCBV.reset live_through_regs reg
      | _ -> ()
    in
    let mark_constrained_def_regs f = function
      | ( Target.Virtual { reg_constr = { contents = UsePhysical phys }; _ }
        | Target.Physical phys ) as r ->
        begin try
          let reg_index = find_reg_index state.regs (Physical phys) in
          Logs.debug (fun m ->
              m "Setting %a as constrained def\n" Target.pp_reg
                state.regs.(reg_index));
          CCBV.set constrained_def_regs reg_index;
          f reg_index r;
          if CCBV.get live_through_regs reg_index then need_reassignment := true
        with _ -> ()
        end
      | _ -> ()
    in
    let k_pair_both_regs = function
      | Target.Tombstone, _ | _, Target.Tombstone -> ()
      | use, def ->
        remove_constrained_use_live_throughs (use, def);
        mark_constrained_def_regs (fun _idx _r -> ()) def
    in
    iter_use_defs ~k_pair_both_regs instr;
    RegSet.iter
      (fun reg ->
        if reg <> Target.Tombstone then
          mark_constrained_def_regs (fun _idx _r -> ()) reg)
      (Target.clobber_regs instr);
    CCBV.iter_true live_through_regs (fun reg ->
        Logs.debug (fun m ->
            m "Live through: %a\n" Target.pp_reg state.regs.(reg)));
    let module EnforceConstraints = struct
      let live_through_regs = live_through_regs
      let constrained_def_regs = constrained_def_regs
      let need_reassignment = !need_reassignment
    end in
    (module EnforceConstraints : EnforceConstraints)

  (** Unlike in the normal preference based register allocation algorithm,
      enforce constraints are only enforced on parallel copies. Constrained uses
      are uses in the pcopy that have a corresponding def, constrained defs are
      definitions at the end which don't have a corresponding use. *)
  let enforce_constraints_assignment (module State : EnforceConstraints) state
      instr =
    let num_regs = Array.length state.regs in
    let open State in
    let cost = Array.make (num_regs * num_regs) 0 in
    for l = 0 to num_regs - 1 do
      for r = 0 to num_regs - 1 do
        if
          (* Don't move a constrained def register
             into a live through register that isn't a constrained def register
             That would clobber a live through register like a callee save register *)
          CCBV.get live_through_regs l
          && (not (CCBV.get constrained_def_regs l))
          && CCBV.get constrained_def_regs r
        then
          Logs.debug (fun m ->
              m "No edge from %a to %a because it clobbers live through"
                Target.pp_reg state.regs.(r) Target.pp_reg state.regs.(l))
        else if
          (* Don't move a live through value that currently occupies a
             constrained def register into another constrained def register
             That register will be clobbered and won't live through the instruction *)
          CCBV.get constrained_def_regs l
          && CCBV.get live_through_regs r
          && CCBV.get constrained_def_regs r
        then
          Logs.debug (fun m ->
              m "No edge from %a to %a because it will be clobbered"
                Target.pp_reg state.regs.(r) Target.pp_reg state.regs.(l))
        else cost.((l * num_regs) + r) <- (if l = r then 8 else 7)
      done
    done;
    (* Remove edges from non-live-through constrained use virtual registers to non-constrained registers
       In other words, you can only move a constrained use to the register in the constraint,
       not to any other register *)
    let remove_constrained_use_edges = function
      | ( Target.Virtual { reg; _ },
          Target.Virtual { reg_constr = { contents = UsePhysical phys }; _ } )
        ->
        let curr_reg = find_reg_index state.regs !reg in
        let constraint_reg = find_reg_index state.regs (Physical phys) in
        if not (CCBV.get live_through_regs curr_reg) then
          for r = 0 to num_regs - 1 do
            if r <> constraint_reg then cost.((r * num_regs) + curr_reg) <- 0
            else cost.((r * num_regs) + curr_reg) <- 9
          done
      | _ -> ()
    in
    iter_use_defs ~k_pair_both_regs:remove_constrained_use_edges instr;
    Hungarian.min_to_max_cost ~max_cost:9 cost;
    Logs.debug (fun m ->
        m "Initial Cost matrix: \n%a\n"
          (pp_cost ~assignment:None ~regs:state.regs ~num_rows:num_regs
             ~num_cols:num_regs)
          cost);
    let permutation =
      Hungarian.solve ~cost ~num_rows:num_regs ~num_cols:num_regs
    in
    Logs.debug (fun m ->
        m "Final Assignment: %a\n" (pp_assignment ~regs:state.regs) permutation);
    Logs.debug (fun m ->
        m "Final Cost matrix: \n%a\n"
          (pp_cost ~assignment:(Some permutation) ~regs:state.regs
             ~num_rows:num_regs ~num_cols:num_regs)
          cost);
    permutation

  let enforce_constraints state uid instr_num pcopy head =
    let s = enforce_constraints_state state uid instr_num pcopy in
    let module State = (val s) in
    if not State.need_reassignment then head
    else
      let assignment = enforce_constraints_assignment s state pcopy in
      (* Don't move live through values that aren't in clobbered registers *)
      for dest = 0 to Array.length state.regs - 1 do
        let src = assignment.(dest) in
        if
          CCBV.get State.live_through_regs src
          && not (CCBV.get State.constrained_def_regs src)
        then assignment.(dest) <- dest
      done;
      permute_values state assignment head

  (* Insert parallel copy instruction in src block to move arguments
     to assigned registers in dest block. *)
  let implement_phi_copies state cfg ~src ~dest =
    let dest_label = Dom.label_of_position dest in
    let zblock, cfg = G.(focus (idd (Dom.label_of_position src)) cfg) in
    let head, last = G.goto_end zblock in
    let get_args instr =
      Target.srcs instr
      |> List.find_map (fun op ->
          match Target.destruct_label op with
          | Some (_, label, args)
            when Option.equal G.equal_label dest_label (Some label) ->
            Some args
          | _ -> None)
      |> Option.value ~default:[]
    in
    let replace_args instr args =
      Target.map_uses
        (fun op ->
          match Target.destruct_label op with
          | Some (typ, label, _)
            when Option.equal G.equal_label dest_label (Some label) ->
            Target.label typ label args
          | _ -> op)
        instr
    in
    let args =
      match last with
      | G.Exit -> []
      | Branch (instr, _) -> get_args instr
      | CBranch (instr, _, _) -> get_args instr
      | Return _ -> []
    in
    let phis =
      match G.(first (fst (focus (idd dest_label) cfg))) with
      | G.Label (_, info) -> info.args
      | Entry -> []
    in
    let permutations = Array.init (Array.length state.regs) (fun r -> r) in
    let args =
      let open Target in
      List.fold_right
        (fun (arg, phi) args ->
          match (Target.destruct_reg arg, phi) with
          | ( Some
                ( Virtual { reg = { contents = arg_reg }; _ }
                | (Physical _ as arg_reg) ),
              ( Virtual { reg = { contents = Physical phi_reg }; _ }
              | Physical phi_reg ) )
            when Requirements.(matches arg_reg && matches (Physical phi_reg)) ->
            let arg_reg_idx = find_reg_index state.regs arg_reg in
            let phi_reg_idx = find_reg_index state.regs (Physical phi_reg) in
            if arg_reg_idx <> phi_reg_idx then begin
              Logs.debug (fun m ->
                  m "Setting jump reg %a to phi reg %a\n" Target.pp_reg
                    state.regs.(arg_reg_idx) Target.pp_reg
                    state.regs.(phi_reg_idx));
              permutations.(phi_reg_idx) <- arg_reg_idx;
              Target.reg (Physical phi_reg) :: args
            end
            else arg :: args
          | _ -> arg :: args)
        (List.combine args phis) []
    in
    let last =
      match last with
      | G.Exit -> last
      | Branch (instr, l) -> Branch (replace_args instr args, l)
      | CBranch (instr, l1, l2) -> CBranch (replace_args instr args, l1, l2)
      | Return _ -> last
    in
    (* todo: phi jump args are killed at end of block,
       once that is fixed, then restore the commented code *)
    let head = permute_values ~permute_dead_regs:true state permutations head in
    G.unfocus ((head, Last last), cfg)

  let color_instruction state uid instr_num head instr =
    let head =
      if Target.is_pcopy instr then
        enforce_constraints state uid instr_num instr head
      else head
    in
    (* Make sure that killed use registers aren't used for optimistic moves,
     because the move would be inserted before the register is killed *)
    let don't_use_for_optimistic_moves =
      CCBV.create ~size:(Array.length state.regs) false
    in
    (* Update instruction uses, replacing virtual registers with physical registers,
       and removing dead uses from the currently occupied registers *)
    let go_use = function
      | reg when not (Requirements.matches reg) -> reg
      | Target.Virtual vreg when dies state uid (Virtual vreg) instr_num ->
        Logs.debug (fun m ->
            m "Killing dead register %a for %a\n" Target.pp_reg
              !(vreg.Target.reg) Target.pp_reg (Virtual vreg));
        let reg = find_reg_index state.regs !(vreg.reg) in
        CCBV.set don't_use_for_optimistic_moves reg;
        state.reg_current_var.(reg) <- None;
        state.reg_current_pref.(reg) <- 0.;
        CCBV.reset state.occupied reg;
        Target.Reg.lower_to_width vreg.width !(vreg.reg)
      | Target.Virtual vreg as reg ->
        Logs.debug (fun m ->
            m "Setting existing colored register %a as %a\n" Target.pp_reg reg
              Target.pp_reg !(vreg.reg));
        Target.Reg.lower_to_width vreg.width !(vreg.reg)
      | reg -> reg
    in
    let instr = Target.map_reg_uses go_use instr in
    (* Assign registers for definitions *)
    let go_def head = function
      | reg when not (Requirements.matches reg) -> (head, reg)
      | Target.Virtual r' as r when Target.equal_reg !(r'.reg) r ->
        let reg, pref, head =
          get_register ~don't_use_for_optimistic_moves state uid r head
        in
        let lowered = Target.Reg.(lower_to_width (width r)) state.regs.(reg) in
        Logs.debug (fun m ->
            m "Attempting to set register for %a to %a\n" Target.pp_reg
              (Virtual r') Target.pp_reg lowered);
        r'.reg := lowered;
        Logs.debug (fun m ->
            match state.liveness.dies uid r with
            | Some dies -> m "Register dies at %d\n" dies
            | None -> m "Register doesn't die %d\n" 0);
        if not (dies state uid r instr_num) then begin
          Logs.debug (fun m ->
              m "Actually set register for %a to %a\n" Target.pp_reg
                (Virtual r') Target.pp_reg lowered);
          CCBV.set state.occupied reg;
          state.reg_current_var.(reg) <- Some r';
          state.reg_current_pref.(reg) <- pref
        end;
        (head, !(r'.reg))
      | Target.Virtual r' -> (head, !(r'.reg))
      | reg -> (head, reg)
    in
    let head, instr = Target.fold_reg_defs go_def head instr in
    (head, instr)

  let color_block state ((first, tail) as block : G.block) : G.block =
    let uid = G.id block in
    let head =
      match first with
      | G.Entry -> G.First first
      | Label (l, info) ->
        (* Don't do optimistic moves when coloring phi nodes
           since moves would be inserted after the phi nodes,
           causing an invalid graph. *)
        let don't_use_for_optimistic_moves =
          CCBV.create ~size:(Array.length state.regs) true
        in
        let head, args =
          List.fold_left_map
            (fun head -> function
              | Target.Virtual phi' as phi
                when Requirements.matches phi
                     && Target.equal_reg !(phi'.reg) phi ->
                let reg, pref, head =
                  get_register ~don't_use_for_optimistic_moves state uid phi
                    head
                in
                let lowered =
                  Target.Reg.(lower_to_width (width phi)) state.regs.(reg)
                in
                Logs.debug (fun m ->
                    m "Setting register for %a to %a\n" Target.pp_reg
                      (Virtual phi') Target.pp_reg lowered);
                phi'.reg := lowered;
                state.reg_current_var.(reg) <- Some phi';
                state.reg_current_pref.(reg) <- pref;
                CCBV.set state.occupied reg;
                (head, !(phi'.reg))
              | r -> (head, r))
            (First first) info.args
        in
        let rec replace_first first = function
          | G.First _ -> G.First first
          | Head (head, mid) -> Head (replace_first first head, mid)
        in
        replace_first (G.Label (l, { info with args })) head
    in
    let rec go instr_num head = function
      | G.Tail (Instruction instr, tail) ->
        let head, instr = color_instruction state uid instr_num head instr in
        go (instr_num + 1) (G.Head (head, Instruction instr)) tail
      | Last l ->
        (* todo: propagate branch args to the affinity chunk *)
        begin match l with
        | G.Exit -> (head, G.Last l)
        | Branch (i, lab) ->
          let head, i = color_instruction state uid instr_num head i in
          (head, Last (Branch (i, lab)))
        | CBranch (i, lab1, lab2) ->
          let head, i = color_instruction state uid instr_num head i in
          (head, Last (CBranch (i, lab1, lab2)))
        | Return i ->
          let head, i = color_instruction state uid instr_num head i in
          (head, Last (Return i))
        end
    in
    let block = G.zip (go 0 head tail) in
    let pos = Dom.position_of_uid uid in
    state.processed.(pos) <- true;
    block

  let after_color_block state (cfg : G.graph) pos : G.graph =
    store_block_state state pos;
    let cfg =
      List.fold_left
        (fun cfg pred ->
          if state.processed.(pred) then begin
            load_block_state state pred;
            implement_phi_copies state cfg ~src:pred ~dest:pos
          end
          else cfg)
        cfg (Dom.predecessors pos)
    in
    load_block_state state pos;
    let succs = Dom.successors pos in
    (* if block only has one successor we can add phi copies for current block *)
    match succs with
    | [ succ ] ->
      if state.processed.(succ) then
        implement_phi_copies state cfg ~src:pos ~dest:succ
      else cfg
    | _ -> cfg

  let build_preferences state graph : unit =
    let preferences = state.preferences in
    let rec handle_operand ?(def = false) uid live = function
      | reg when not (Requirements.matches reg) -> ()
      | Target.Virtual { id; reg_constr = { contents = ReuseOperand reg }; _ }
        when def ->
        (* add preferences to use variable when there is a reuse operand def *)
        let op = reg.id in
        for i = 0 to Array.length preferences.(op) - 1 do
          preferences.(op).(i) <- preferences.(op).(i) +. preferences.(id).(i)
        done
      | Target.Virtual { id; reg_constr = { contents = UsePhysical phys }; _ }
        ->
        begin try
          let reg = find_reg_index state.regs (Target.Physical phys) in
          let weight = state.block_execution_frequency uid in
          let penalty =
            weight *. if def then Weights.def_factor else Weights.use_factor
          in
          (* give penalties to all registers that are not the constrained register. *)
          for i = 0 to Array.length preferences.(id) - 1 do
            if i <> reg then
              preferences.(id).(i) <- preferences.(id).(i) -. penalty
          done;
          let penalty = penalty *. Weights.neighbor_factor in
          (* give penalties to all other live variables for the constrained register *)
          CCBV.iter_true live (fun live ->
              if live <> id then
                preferences.(live).(reg) <- preferences.(live).(reg) -. penalty)
        with _ -> ()
        end
      | _ -> ()
    in
    let handle_pcopy = function
      | r1, r2 when not Requirements.(matches r1 && matches r2) -> ()
      | ( Target.Virtual { id = src; _ },
          Target.Virtual
            { id = dest; reg_constr = { contents = UsePhysical _ }; _ } ) ->
        (* add preferences to use variable when there is a pcopy to a constrained def *)
        for i = 0 to Array.length preferences.(src) - 1 do
          preferences.(src).(i) <-
            preferences.(src).(i) +. preferences.(dest).(i)
        done
      | _ -> ()
    in
    let handle_instruction uid live (instr : Target.instr) =
      iter_of_fold Target.fold_reg_defs
        (handle_operand ~def:true uid live)
        instr;
      let defs =
        Target.defs instr |> Target.RegSet.elements |> List.filter_map vreg_id
        |> CCBV.of_list
      in
      CCBV.diff_into ~into:live defs;
      iter_of_fold Target.fold_reg_uses (handle_operand uid live) instr;
      let uses =
        Target.uses instr |> Target.RegSet.elements |> List.filter_map vreg_id
        |> CCBV.of_list
      in
      CCBV.union_into ~into:live uses;
      if Target.is_pcopy instr then
        iter_use_defs ~k_pair_both_regs:handle_pcopy instr
    in
    let go_block block =
      let uid = G.id block in
      let live_out = state.liveness.live_out uid in
      let live =
        CCBV.of_list (List.filter_map vreg_id (Target.RegSet.elements live_out))
      in
      let head, last = G.(goto_end (unzip block)) in
      begin match last with
      | G.Exit -> ()
      | Branch (i, _) -> handle_instruction uid live i
      | CBranch (i, _, _) -> handle_instruction uid live i
      | Return i -> handle_instruction uid live i
      end;
      let rec go_head = function
        | G.Head (head, Instruction i) ->
          handle_instruction uid live i;
          go_head head
        | First _ -> () (* ignore phis *)
      in
      go_head head
    in
    let rpo = G.reverse_postorder_dfs graph in
    List.iter go_block rpo

  let create_congruence_class state classes graph block =
    let live =
      let live_out = state.liveness.live_out (G.id block) in
      CCBV.of_list (List.filter_map vreg_id (Target.RegSet.elements live_out))
    in
    let liveness_transfer instr =
      let defs =
        Target.defs instr |> Target.RegSet.elements |> List.filter_map vreg_id
        |> CCBV.of_list
      in
      let uses =
        Target.uses instr |> Target.RegSet.elements |> List.filter_map vreg_id
        |> CCBV.of_list
      in
      CCBV.diff_into ~into:live defs;
      CCBV.union_into ~into:live uses
    in
    let handle_jump_arg succ args i arg =
      let succ = G.idd (Some succ) in
      let live =
        Target.RegSet.filter
          (fun reg -> Option.is_some (vreg_id reg))
          (state.liveness.live_in succ)
      in
      let check_interferes v =
        Unionfind.equal_repr
          (Unionfind.find classes (Target.index v))
          (Unionfind.find classes (Target.index arg))
      in
      (* interferes if anything in live_in of block successor has the same set representative as jump arg
       or if other args in jump has same set representative as jump arg *)
      let interferes =
        RegSet.exists check_interferes live
        || args
           |> List.filter_map (fun op ->
               match Target.destruct_reg op with
               | Some r when not (Target.equal_reg r arg) -> Some r
               | _ -> None)
           |> List.exists check_interferes
      in
      (* if no interference, merge jump arg and successor phi classes and add preferences to set representative *)
      if not interferes then
        let phi =
          match G.(first (fst (focus succ graph))) with
          | G.Entry ->
            failwith
              "create_congruence_class: jump with arguments to entry block"
          | Label (_, info) ->
            begin match List.nth_opt info.args i with
            | Some phi -> phi
            | None ->
              failwith
                "create_congruence_class: jump has different arity to phis"
            end
        in
        let arg_repr = Unionfind.find classes (Target.index arg) in
        let phi_repr = Unionfind.find classes (Target.index phi) in
        let merged_repr = Unionfind.union classes arg_repr phi_repr in
        let other_repr =
          if Unionfind.equal_repr merged_repr phi_repr then arg_repr
          else phi_repr
        in
        let merged = state.preferences.(Unionfind.to_int merged_repr) in
        let other = state.preferences.(Unionfind.to_int other_repr) in
        for r = 0 to Array.length state.regs - 1 do
          merged.(r) <- merged.(r) +. other.(r)
        done
    in
    let handle_jump instr =
      List.iter
        (fun op ->
          match Target.destruct_label op with
          | Some (_, succ, args) ->
            List.iteri
              (fun i op ->
                match Target.destruct_reg op with
                | Some r when Requirements.matches r ->
                  handle_jump_arg succ args i r
                | _ -> ())
              args
          | _ -> ())
        (Target.srcs instr)
    in
    let head, last = G.(goto_end (unzip block)) in
    begin match last with
    | G.Exit -> ()
    | Branch (instr, _) ->
      handle_jump instr;
      liveness_transfer instr
    | CBranch (instr, _, _) ->
      handle_jump instr;
      liveness_transfer instr
    | Return instr -> liveness_transfer instr
    end;
    let handle_reuse_operand_def = function
      | Target.Virtual { id; reg_constr = { contents = ReuseOperand op }; _ } ->
        let interferes = ref false in
        let exception Break in
        (* if any current live variables has the same set representative as the reused operand then it interferes *)
        begin try
          CCBV.iter_true live @@ fun v ->
          if Unionfind.(equal_repr (find classes v) (find classes op.id)) then begin
            interferes := true;
            raise Break
          end
        with Break -> ()
        end;
        (* if no interference then merge classes for reuse operand def and use variables *)
        if not !interferes then
          ignore
            Unionfind.(union classes (find classes id) (find classes op.id))
      | _ -> ()
    in
    let rec go_head = function
      | G.First _ -> ()
      | Head (head, Instruction instr) ->
        iter_of_fold Target.fold_reg_defs handle_reuse_operand_def instr;
        liveness_transfer instr;
        go_head head
    in
    go_head head

  let set_congruence_prefs state classes v =
    let v_repr = Unionfind.(to_int (find classes v)) in
    if v <> v_repr then
      Array.blit state.preferences.(v_repr) 0 state.preferences.(v) 0
        (Array.length state.preferences.(v))

  let combine_congruence_classes state graph =
    let classes = Unionfind.create state.num_vars in
    let rpo = G.reverse_postorder_dfs graph in
    List.iter (create_congruence_class state classes graph) rpo;
    Array.iteri
      (fun v _ -> set_congruence_prefs state classes v)
      state.preferences

  let rec add_trace trace seen order block =
    if not seen.(block) then begin
      let best_pred =
        Dom.predecessors block
        |> List.filter (fun pred -> not (Dom.dominates block pred))
        |> List.fold_left
             (function
               | None -> fun pred -> Some pred
               | Some best ->
                 fun pred ->
                   Some (if trace.(best) < trace.(pred) then pred else best))
             None
      in
      let order =
        match best_pred with
        | Some pred -> add_trace trace seen order pred
        | None -> order
      in
      seen.(block) <- true;
      block :: order
    end
    else order

  let blockorder state =
    let trace = Array.make Dom.size 0. in
    for b = Dom.size - 1 downto 0 do
      let uid = G.idd (Dom.label_of_position b) in
      let t =
        List.fold_left
          (fun acc pred -> max acc trace.(pred))
          0. (Dom.predecessors b)
      in
      trace.(b) <- t +. state.block_execution_frequency uid
    done;
    let blocks = Array.init Dom.size (fun i -> i) in
    Array.sort (fun a b -> Float.compare trace.(a) trace.(b)) blocks;
    let seen = Array.make Dom.size false in
    List.rev @@ Array.fold_left (add_trace trace seen) [] blocks

  let create_phi state cfg pos v =
    let rec get_reg v' =
      match v' with
      | Target.Virtual { reg; _ } when not (Target.equal_reg !reg v') -> !reg
      | Target.Physical _ -> v'
      | _ ->
        if not (Target.equal_reg v v') then begin
          let default_reg = get_reg v in
          Logs.debug (fun m ->
              m "create_phi: uncolored register %a, using default %a\n"
                Target.pp_reg v' Target.pp_reg default_reg);
          default_reg
        end
        else
          failwith
          @@ Format.asprintf "create_phi: uncolored register %a" Target.pp_reg v
    in
    let phi_block_label = Dom.label_of_position pos in
    (* add phi to block label at pos *)
    let (head, tail), cfg = G.focus (G.idd phi_block_label) cfg in
    let head =
      match head with
      | G.First (Label (l, info)) ->
        G.First (Label (l, { info with args = get_reg v :: info.args }))
      | First Entry -> failwith "create_phi: cannot create phi for entry block"
      | Head _ -> failwith "create_phi: expected first"
    in
    let cfg = G.unfocus ((head, tail), cfg) in
    (* go into every predecessor of the block and add the phi argument to the end of its jump *)
    let go_pred cfg pred =
      load_block_state state pred;
      let zblock, cfg = G.(focus (idd (Dom.label_of_position pred)) cfg) in
      let head, last = G.goto_end zblock in
      (* if predecessor is unprocessed, insert the uncolored virtual register,
         it will be colored with the right register later. *)
      let v = if state.processed.(pred) then get_reg v else v in
      let rewrite_edge instr =
        let add_phi_arg op =
          match Target.destruct_label op with
          | Some (typ, l, ops) when phi_block_label = Some l ->
            Target.label typ l (Target.reg v :: ops)
          | _ -> op
        in
        Target.map_uses add_phi_arg instr
      in
      let last =
        match last with
        | Exit | Return _ -> last
        | Branch (instr, l) -> Branch (rewrite_edge instr, l)
        | CBranch (instr, l1, l2) -> CBranch (rewrite_edge instr, l1, l2)
      in
      G.unfocus ((head, Last last), cfg)
    in
    let cfg = List.fold_left go_pred cfg (Dom.predecessors pos) in
    load_block_state state pos;
    cfg

  let color_graph state args cfg k_prefs =
    build_preferences state cfg;
    combine_congruence_classes state cfg;
    k_prefs state;
    let go_block cfg pos =
      let uid = G.idd (Dom.label_of_position pos) in
      Logs.debug (fun m -> m "Coloring block %d:\n" uid);
      let preds = Dom.predecessors pos in
      if not @@ CCList.is_empty preds then begin
        load_block_state ~copy:true state (List.hd preds);
        store_block_state state pos
      end;
      load_block_state state pos;
      state.select_state.curr_block <- uid;

      (* color initial arguments for entry block *)
      let zblock, cfg = G.focus uid cfg in
      let zblock =
        if uid = G.entry_uid then
          let head, tail = zblock in
          let head =
            RegSet.fold
              (function
                | Target.Virtual r' as r
                  when Requirements.matches r && Target.equal_reg !(r'.reg) r ->
                  fun head ->
                    let reg, pref, head =
                      get_register state G.entry_uid r head
                    in
                    let lowered =
                      Target.Reg.(lower_to_width (width r)) state.regs.(reg)
                    in
                    r'.reg := lowered;
                    state.reg_current_var.(reg) <- Some r';
                    state.reg_current_pref.(reg) <- pref;
                    CCBV.set state.occupied reg;
                    head
                | _ -> fun head -> head)
              args head
          in
          (head, tail)
        else zblock
      in
      let cfg = G.(unfocus (zblock, cfg)) in

      Logs.debug (fun m ->
          m "Current vars: %s\n"
            ([%show: Target.reg option list]
               (List.map
                  (Option.map (fun v -> Target.Virtual v))
                  (Array.to_list state.reg_current_var))));

      (* for each live in, check if it is the same across predecessors
       if not, create a phi node *)
      let live_in =
        state.liveness.live_in (G.idd (Dom.label_of_position pos))
      in
      let set_live_in v cfg =
        try
          Logs.debug (fun m -> m "Live in: %a\n" Target.pp_reg v);
          let assigned = get_block_reg state pos v in
          let pred_needs_to_create_phi pred =
            if not state.processed.(pred) then
              (* always create phi for backedge *)
              true
            else begin
              Logs.debug (fun m ->
                  m "Checking pred %d for block %d\n"
                    (G.idd (Dom.label_of_position pred))
                    uid);
              (not (CCBV.get state.saved_occupied.(pred) assigned))
              || Option.map
                   (fun v -> v.Target.id)
                   state.saved_reg_current_var.(pred).(assigned)
                 <> Some (Target.index v)
            end
          in
          if List.exists pred_needs_to_create_phi preds then begin
            Logs.debug (fun m ->
                m "Block %d needs to create phi for %a" uid Target.pp_reg v);
            create_phi state cfg pos v
          end
          else cfg
        with NotColoredYet -> cfg
      in
      let cfg = Target.RegSet.fold set_live_in live_in cfg in

      Logs.debug (fun m ->
          m "Block %d Occupied: %a\n" uid
            (Format.pp_print_list
               ~pp_sep:(fun fmt _ -> Format.fprintf fmt ", ")
               Target.pp_reg)
            (List.map (fun r -> state.regs.(r)) (CCBV.to_list state.occupied)));

      (* now color registers for all the instructions in block *)
      let zblock, cfg = G.focus uid cfg in
      let block = color_block state (G.zip zblock) in
      let cfg = G.(unfocus (unzip block, cfg)) in
      (* drop registers that don't hold a value live at block exit *)
      let live_out = state.liveness.live_out uid in
      for r = 0 to Array.length state.regs - 1 do
        match state.reg_current_var.(r) with
        | Some v
          when CCBV.get state.occupied r
               && not (Target.RegSet.mem (Target.Virtual v) live_out) ->
          CCBV.reset state.occupied r;
          state.reg_current_var.(r) <- None;
          state.reg_current_pref.(r) <- 0.
        | _ -> ()
      done;
      after_color_block state cfg pos
    in
    let blockorder = blockorder state in
    Logs.debug (fun m ->
        m "Block order: %s\n"
          ([%show: G.label option list]
             (List.map Dom.label_of_position blockorder)));
    List.fold_left go_block cfg blockorder

  let init_state ~select_state ~num_vars ~regs ~block_execution_frequency
      ~liveness =
    {
      select_state;
      regs;
      block_execution_frequency;
      liveness;
      reg_current_var = Array.make (Array.length regs) None;
      reg_current_pref = Array.make (Array.length regs) 0.;
      occupied = CCBV.create ~size:(Array.length regs) false;
      saved_reg_current_var =
        Array.init Dom.size (fun _ -> Array.make (Array.length regs) None);
      saved_reg_current_pref =
        Array.init Dom.size (fun _ -> Array.make (Array.length regs) 0.);
      saved_occupied =
        Array.init Dom.size (fun _ ->
            CCBV.create ~size:(Array.length regs) false);
      processed = Array.make Dom.size false;
      num_vars;
      preferences = Array.make_matrix num_vars (Array.length regs) 0.;
    }
end

module X86Helper
    (Loop :
      Loopnesting.S
        with type Dom.label = X86.Cfg.label
         and type Dom.position = int
         and type Dom.uid = int
         and type Dom.graph = X86.Cfg.graph)
    (RegClass : Spill.RegClass with module Target = X86.Target) =
struct
  module X86Spill = Spill.X86 (RegClass)
  module Regalloc =
    Make (X86.Target) (X86.Cfg) (Select_x86.State) (X86Spill.Liveness)
      (Loop.Dom)
      (X86Spill.Matches)
  let regalloc ?(args = X86.Target.RegSet.empty)
      ?(regs =
        X86.Regs.int_regs |> Array.of_list
        |> Array.map (fun r -> X86.Target.Physical r)) state cfg k_prefs =
    (* have to recalculate because added spills may have modified the instruction numbers *)
    let liveness = X86Spill.Liveness.calc cfg in
    let module Freq = Execfreq.Make (X86.Cfg) (Loop) (X86.ExecfreqRequirements)
    in
    let block_execution_frequency uid =
      Freq.bfreq.(Loop.Dom.position_of_uid uid)
    in
    let num_vars =
      X86.Regs.start_virtual_counter
      + Utils.IntHashtbl.length state.Select_x86.State.vreg_block
      + 1
    in
    let alloc_state =
      Regalloc.init_state ~select_state:state ~num_vars
        ~block_execution_frequency ~liveness ~regs
    in
    Regalloc.color_graph alloc_state args cfg k_prefs
end
module ArmHelper
    (Loop :
      Loopnesting.S
        with type Dom.label = Arm.Cfg.label
         and type Dom.position = int
         and type Dom.uid = int
         and type Dom.graph = Arm.Cfg.graph)
    (RegClass : Spill.RegClass with module Target = Arm.Target) =
struct
  module ArmSpill = Spill.Arm (RegClass)
  module Regalloc =
    Make (Arm.Target) (Arm.Cfg) (Select_arm.State) (ArmSpill.Liveness)
      (Loop.Dom)
      (ArmSpill.Matches)
  let regalloc ?(args = Arm.Target.RegSet.empty)
      ?(regs =
        Arm.Regs.int_regs |> Array.of_list
        |> Array.map (fun r -> Arm.Target.Physical r)) state cfg k_prefs =
    (* have to recalculate because added spills may have modified the instruction numbers *)
    let liveness = ArmSpill.Liveness.calc cfg in
    let module Freq = Execfreq.Make (Arm.Cfg) (Loop) (Arm.ExecfreqRequirements)
    in
    let block_execution_frequency uid =
      Freq.bfreq.(Loop.Dom.position_of_uid uid)
    in
    let num_vars =
      Arm.Regs.start_virtual_counter
      + Utils.IntHashtbl.length state.Select_arm.State.vreg_block
      + 1
    in
    let alloc_state =
      Regalloc.init_state ~select_state:state ~num_vars
        ~block_execution_frequency ~liveness ~regs
    in
    Regalloc.color_graph alloc_state args cfg k_prefs
end

let%expect_test "Nested loops register allocation" =
  let cfg = Examples.nested_loops in
  let state = Select_x86.State.init () in
  let _, cfg = Select_x86.codegen_test_helper state cfg in
  let extra = X86.Cfg.precalculate_edges cfg in
  let module Dom = Dominator.Make (X86.Cfg) ((val extra)) in
  let module Loop = Loopnesting.Make (X86.Cfg) (Dom) in
  let module RegClass = struct
    module Target = X86.Target
    let reg_class = X86.Target.Int
    let k = 16
  end in
  let module X86Spill = Spill.X86 (RegClass) in
  let cfg = X86Spill.spill_helper (module Loop) state cfg in
  let module Helper = X86Helper (Loop) (RegClass) in
  let cfg =
    Helper.regalloc state cfg @@ fun state ->
    Format.printf "%a\n"
      (Helper.Regalloc.pp_preferences state.regs)
      state.preferences;
    [%expect
      {|
    [0 -> [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 1 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 2 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 3 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 4 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 5 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 6 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 7 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 8 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 9 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 10 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 11 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 12 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 13 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 14 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 15 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 16 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 17 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 18 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 19 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 20 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 21 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 22 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 23 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 24 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 25 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 26 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 27 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 28 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 29 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 30 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 31 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 32 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 33 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 34 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 35 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 36 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 37 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 38 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 39 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 40 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 41 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 42 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000]]
    |}]
  in
  Format.printf "%a" X86.Printer.pp_graph cfg;
  [%expect
    {|
      movq %rax, $0
      jmp label6
    label1(local=false)():
      exit
    label2(local=false)(%rax):
      jl label3, label1, %rax, $100
    label3(local=false)():
      movq %rbx, %rax
      jmp label4(%rax, %rbx)
    label4(local=false)(%rax, %rbx):
      jl label5, label2(%rax), %rbx, $100
    label5(local=false)():
      movq %rax, %rax
      addq %rax, %rax, $1
      movq %rax, %rax
      movq %rbx, %rbx
      addq %rbx, %rbx, $1
      movq %rbx, %rbx
      jmp label4(%rax, %rbx)
    label6(local=false)():
      jmp label2(%rax)
    |}]

let%expect_test "Fibonacci register allocation" =
  let cfg = Examples.fibonacci in
  let state = Select_x86.State.init () in
  let args, cfg =
    Select_x86.codegen_test_helper ~args:[ (TInteger64, "v") ] state cfg
  in
  let extra = X86.Cfg.precalculate_edges cfg in
  let module Dom = Dominator.Make (X86.Cfg) ((val extra)) in
  let module Loop = Loopnesting.Make (X86.Cfg) (Dom) in
  let module RegClass = struct
    module Target = X86.Target
    let reg_class = X86.Target.Int
    let k = 16
  end in
  let module X86Spill = Spill.X86 (RegClass) in
  let cfg = X86Spill.spill_helper ~args (module Loop) state cfg in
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
    |}];
  let module Helper = X86Helper (Loop) (RegClass) in
  let cfg =
    Helper.regalloc ~args:(X86.Target.RegSet.of_list args) state cfg
    @@ fun state ->
    Format.printf "%a\n"
      (Helper.Regalloc.pp_preferences state.regs)
      state.preferences;
    [%expect
      {|
    [0 -> [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 1 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 2 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 3 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 4 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 5 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 6 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 7 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 8 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 9 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 10 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 11 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 12 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 13 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 14 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 15 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 16 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 17 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 18 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 19 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 20 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 21 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 22 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 23 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 24 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 25 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 26 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 27 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 28 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 29 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 30 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 31 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 32 ->
    [rax: -1.000000, rbx: -1.000000, rcx: -1.000000, rdx: -1.000000, rsi: -1.000000, rdi: 0.000000, rsp: -1.000000, rbp: -1.000000, r8: -1.000000, r9: -1.000000, r10: -1.000000, r11: -1.000000, r12: -1.000000, r13: -1.000000, r14: -1.000000, r15: -1.000000], 33 ->
    [rax: -0.088000, rbx: 0.000000, rcx: -0.044000, rdx: -0.044000, rsi: -0.044000, rdi: -0.132000, rsp: 0.000000, rbp: 0.000000, r8: -0.044000, r9: -0.044000, r10: -0.044000, r11: -0.044000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 34 ->
    [rax: 0.000000, rbx: -2.000000, rcx: -2.000000, rdx: -2.000000, rsi: -2.000000, rdi: -2.000000, rsp: -2.000000, rbp: -2.000000, r8: -2.000000, r9: -2.000000, r10: -2.000000, r11: -2.000000, r12: -2.000000, r13: -2.000000, r14: -2.000000, r15: -2.000000], 35 ->
    [rax: -0.088000, rbx: 0.000000, rcx: -0.044000, rdx: -0.044000, rsi: -0.044000, rdi: -0.132000, rsp: 0.000000, rbp: 0.000000, r8: -0.044000, r9: -0.044000, r10: -0.044000, r11: -0.044000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 36 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 37 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 38 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 39 ->
    [rax: 0.000000, rbx: -0.440000, rcx: -0.484000, rdx: -0.484000, rsi: -0.484000, rdi: -0.484000, rsp: -0.440000, rbp: -0.440000, r8: -0.484000, r9: -0.484000, r10: -0.484000, r11: -0.484000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 40 ->
    [rax: -0.220000, rbx: -0.220000, rcx: 0.000000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 41 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: 0.000000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 42 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: 0.000000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 43 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: 0.000000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 44 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: 0.000000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 45 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: 0.000000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 46 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: 0.000000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 47 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: 0.000000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 48 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 49 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 50 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 51 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 52 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 53 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 54 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 55 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 56 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 57 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 58 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 59 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 60 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 61 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 62 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 63 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 64 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 65 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 66 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 67 ->
    [rax: -0.440000, rbx: -0.440000, rcx: -0.440000, rdx: -0.440000, rsi: -0.440000, rdi: 0.000000, rsp: -0.440000, rbp: -0.440000, r8: -0.440000, r9: -0.440000, r10: -0.440000, r11: -0.440000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 68 ->
    [rax: 0.000000, rbx: -0.440000, rcx: -0.484000, rdx: -0.484000, rsi: -0.484000, rdi: -0.484000, rsp: -0.440000, rbp: -0.440000, r8: -0.484000, r9: -0.484000, r10: -0.484000, r11: -0.484000, r12: -0.440000, r13: -0.440000, r14: -0.440000, r15: -0.440000], 69 ->
    [rax: -0.220000, rbx: -0.220000, rcx: 0.000000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 70 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: 0.000000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 71 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: 0.000000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 72 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: 0.000000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 73 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: 0.000000, r9: -0.220000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 74 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: 0.000000, r10: -0.220000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 75 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: 0.000000, r11: -0.220000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 76 ->
    [rax: -0.220000, rbx: -0.220000, rcx: -0.220000, rdx: -0.220000, rsi: -0.220000, rdi: -0.220000, rsp: -0.220000, rbp: -0.220000, r8: -0.220000, r9: -0.220000, r10: -0.220000, r11: 0.000000, r12: -0.220000, r13: -0.220000, r14: -0.220000, r15: -0.220000], 77 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 78 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 79 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 80 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 81 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 82 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 83 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 84 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 85 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 86 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 87 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 88 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 89 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 90 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 91 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 92 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 93 ->
    [rax: 0.000000, rbx: -2.000000, rcx: -2.000000, rdx: -2.000000, rsi: -2.000000, rdi: -2.000000, rsp: -2.000000, rbp: -2.000000, r8: -2.000000, r9: -2.000000, r10: -2.000000, r11: -2.000000, r12: -2.000000, r13: -2.000000, r14: -2.000000, r15: -2.000000], 94 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 95 ->
    [rax: 0.000000, rbx: 0.000000, rcx: 0.000000, rdx: 0.000000, rsi: 0.000000, rdi: 0.000000, rsp: 0.000000, rbp: 0.000000, r8: 0.000000, r9: 0.000000, r10: 0.000000, r11: 0.000000, r12: 0.000000, r13: 0.000000, r14: 0.000000, r15: 0.000000], 96 ->
    [rax: 0.000000, rbx: -2.000000, rcx: -2.000000, rdx: -2.000000, rsi: -2.000000, rdi: -2.000000, rsp: -2.000000, rbp: -2.000000, r8: -2.000000, r9: -2.000000, r10: -2.000000, r11: -2.000000, r12: -2.000000, r13: -2.000000, r14: -2.000000, r15: -2.000000], 97 ->
    [rax: 0.000000, rbx: -2.000000, rcx: -2.000000, rdx: -2.000000, rsi: -2.000000, rdi: -2.000000, rsp: -2.000000, rbp: -2.000000, r8: -2.000000, r9: -2.000000, r10: -2.000000, r11: -2.000000, r12: -2.000000, r13: -2.000000, r14: -2.000000, r15: -2.000000]]
    |}];
    let rec reg =
      X86.Target.Virtual
        {
          id = 8;
          reg_class = Int;
          width = 8;
          reg = ref reg;
          reg_constr = ref (X86.Target.UsePhysical X86.Regs.rcx);
        }
    in
    let label = X86.Cfg.(block_label (zip (fst (X86.Cfg.focus 3 cfg)))) in
    Format.printf "Label: %a\n" (Format.pp_print_option X86.Cfg.pp_label) label;
    let dies = state.liveness.dies 3 reg in
    Format.printf "8(rcx) dies at: %a\n"
      Format.(pp_print_option pp_print_int)
      dies;
    [%expect {|
    Label: (3, "label3")
    8(rcx) dies at:
    |}]
  in
  Format.printf "%a" X86.Printer.pp_graph cfg;
  [%expect
    {|
      pcopy [(%rbx, %rdi)]
      jle label2, label3, %rbx, $1
    label1(local=false)(%rax):
      pcopy [(%rax, %rax)]
      ret %rax
    label2(local=false)():
      movq %rax, %rbx
      jmp label1(%rax)
    label3(local=false)():
      movq %rdi, %rbx
      subq %rdi, %rdi, $1
      pcopy [(%rdi, %rdi)]
      pcopy []
      call %rax, %rcx, %rdx, %rsi, %rdi, %r8, %r9, %r10, %r11, %48f(%xmm0), %49f(%xmm1), %50f(%xmm2), %51f(%xmm3), %52f(%xmm4), %53f(%xmm5), %54f(%xmm6), %55f(%xmm7), %56f(%xmm8), %57f(%xmm9), %58f(%xmm10), %59f(%xmm11), %60f(%xmm12), %61f(%xmm13), %62f(%xmm14), %63f(%xmm15), %rdi, fibonacci
      movq %r13, %rax
      movq %rdi, %rbx
      subq %rdi, %rdi, $2
      pcopy [(%rdi, %rdi)]
      pcopy []
      call %rax, %rcx, %rdx, %rsi, %rdi, %r8, %r9, %r10, %r11, %77f(%xmm0), %78f(%xmm1), %79f(%xmm2), %80f(%xmm3), %81f(%xmm4), %82f(%xmm5), %83f(%xmm6), %84f(%xmm7), %85f(%xmm8), %86f(%xmm9), %87f(%xmm10), %88f(%xmm11), %89f(%xmm12), %90f(%xmm13), %91f(%xmm14), %92f(%xmm15), %rdi, fibonacci
      movq %rax, %rax
      movq %rbx, %r13
      addq %rbx, %rbx, %rax
      movq %rax, %rbx
      jmp label1(%rax)
    |}]
