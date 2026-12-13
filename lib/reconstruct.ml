module type Target = sig
  include Deadcode.Target
  module RegHashtbl : Hashtbl.S with type key = reg
  val subst_reg_operand : (reg -> reg) -> operand -> operand
end

module Make
    (Target : Target)
    (G :
      module type of Graph.Make (Target))
        (Dom : Dominator.S with type label = G.label and type uid = G.uid) =
struct
  module PhiSet = CCSet.Make (struct
    type t = G.Target.reg * G.uid
    let compare = compare
  end)

  module InsertPhiCfg =
    Construct.InsertPhis.Make (G) (Target.RegSet) (Target.RegHashtbl)

  (* todo: cache reaching def for block *)
  let compute_reaching_def all_defs graph head =
    let rec go = function
      | G.First f ->
        let uid =
          match f with
          | G.Entry -> G.entry_uid
          | G.Label ((uid, _), _) -> uid
        in
        let defs =
          match f with
          | G.Entry -> Target.RegSet.empty
          | G.Label (_, info) ->
            Target.RegSet.(inter (of_list info.args) all_defs)
        in
        if Target.RegSet.is_empty defs then
          (* walk up dominator tree *)
          let parent =
            Dom.(G.idd (label_of_position (idom (position_of_uid uid))))
          in
          if parent = uid then
            let pp_sep fmt () = Format.fprintf fmt "," in
            failwith
            @@ Format.asprintf "no reaching def for %a on block %d"
                 (Format.pp_print_seq ~pp_sep Target.pp_reg)
                 (Target.RegSet.to_seq all_defs)
                 uid
          else
            let head, _ = G.(goto_end (fst (focus parent graph))) in
            go head
        else (Target.RegSet.min_elt defs, Some uid)
      | G.Head (head, Instruction instr) ->
        let defs = Target.(RegSet.inter (defs instr) all_defs) in
        if Target.RegSet.is_empty defs then go head
        else (Target.RegSet.min_elt defs, None)
    in
    go head

  let reconstruct (test : G.uid -> G.Target.reg -> bool)
      (fresh : unit -> G.Target.reg) (old_def : G.uid * Target.reg)
      (cloned_defs : (G.uid * Target.reg) list) (graph : G.graph) : G.graph =
    (* for every block in iterated dominance frontier, place a phi with fresh definition *)
    let new_phis = Target.RegHashtbl.create Utils.hashtbl_size in
    let graph =
      InsertPhiCfg.insert_phis
        (fun _ -> fresh ())
        test new_phis
        (module Dom)
        (fun uid ->
          if
            uid = fst old_def || List.exists (fun (b, _) -> b = uid) cloned_defs
          then Target.RegSet.singleton (snd old_def)
          else Target.RegSet.empty)
        graph
    in
    let phis = Target.RegHashtbl.to_seq new_phis |> PhiSet.of_seq in
    let live_phis = ref PhiSet.empty in
    let all_defs =
      PhiSet.to_list phis |> List.map fst |> Target.RegSet.of_list
      |> Target.RegSet.union (Target.RegSet.of_list (List.map snd cloned_defs))
      |> Target.RegSet.add (snd old_def)
    in
    let phi_worklist = ref PhiSet.empty in
    let blocks = G.reverse_postorder_dfs graph in
    let go_block graph block =
      let zblock = G.unzip block in
      let handle_instruction head instr =
        let go_use reg =
          if Target.equal_reg reg (snd old_def) then begin
            let reaching_def, is_phi =
              compute_reaching_def all_defs graph head
            in
            begin match is_phi with
            | Some phi_block_uid ->
              phi_worklist :=
                PhiSet.add (reaching_def, phi_block_uid) !phi_worklist
            | _ -> ()
            end;
            reaching_def
          end
          else reg
        in
        Target.(map_uses (subst_reg_operand go_use)) instr
      in
      let rec go = function
        | head, G.Tail (Instruction i, t) ->
          go (G.Head (head, Instruction (handle_instruction head i)), t)
        | head, G.Last l ->
          let l =
            match l with
            | G.Exit -> G.Exit
            | G.Branch (i, l) -> G.Branch (handle_instruction head i, l)
            | G.CBranch (i, l1, l2) ->
              G.CBranch (handle_instruction head i, l1, l2)
            | G.Return i -> G.Return (handle_instruction head i)
          in
          (head, G.Last l)
      in
      let zblock = go zblock in
      G.unfocus (zblock, graph)
    in
    let graph = List.fold_left go_block graph blocks in
    let rec phi_reaching_def phi_worklist graph =
      if PhiSet.is_empty phi_worklist then graph
      else
        let phi, phi_block_uid = PhiSet.min_elt phi_worklist in
        live_phis := PhiSet.add (phi, phi_block_uid) !live_phis;
        let phi_worklist = PhiSet.remove (phi, phi_block_uid) phi_worklist in
        let fold_pred (phi_worklist, graph) pred =
          let block, graph =
            G.(focus (idd (Dom.label_of_position pred)) graph)
          in
          let head, last = G.goto_end block in
          let compute_reaching_def =
            lazy (compute_reaching_def all_defs graph head)
          in
          (* add reaching_def to last where phi arg is in phi_block_uid *)
          let args =
            match G.(first (fst (focus phi_block_uid graph))) with
            | G.Entry -> []
            | G.Label (_, info) -> info.args
          in
          let go_use op =
            match Target.destruct_label op with
            | Some (l_typ, ((uid, _) as l), ops)
              when uid = phi_block_uid && List.(length ops <> length args) ->
              let reaching_def, _ = Lazy.force compute_reaching_def in
              Target.(label l_typ l (Reg.to_operand reaching_def :: ops))
            | _ -> op
          in
          let last =
            match last with
            | G.Exit -> G.Exit
            | G.Branch (i, l) -> G.Branch (Target.map_uses go_use i, l)
            | G.CBranch (i, l1, l2) ->
              G.CBranch (Target.map_uses go_use i, l1, l2)
            | G.Return i -> G.Return i
          in
          let graph = G.unfocus ((head, G.Last last), graph) in
          (* Only add reaching def if it has already been computed *)
          if Lazy.is_val compute_reaching_def then
            let reaching_def, is_phi = Lazy.force compute_reaching_def in
            match is_phi with
            | Some block_uid ->
              (PhiSet.add (reaching_def, block_uid) phi_worklist, graph)
            | None -> (phi_worklist, graph)
          else (phi_worklist, graph)
        in
        let phi_worklist, graph =
          List.fold_left fold_pred (phi_worklist, graph)
            Dom.(predecessors (position_of_uid phi_block_uid))
        in
        phi_reaching_def phi_worklist graph
    in
    (* Remove dead phis before returning the graph *)
    let graph = phi_reaching_def !phi_worklist graph in
    let dead_phis = PhiSet.diff phis !live_phis in
    let remove_dead_phi (phi, phi_block_uid) graph =
      let zblock, graph = G.focus phi_block_uid graph in
      let zblock =
        G.map_first
          (function
            | G.Label (l, info) ->
              G.Label
                ( l,
                  {
                    info with
                    args =
                      List.filter
                        (fun r -> not (Target.equal_reg r phi))
                        info.args;
                  } )
            | f -> f)
          zblock
      in
      G.unfocus (zblock, graph)
    in
    PhiSet.fold remove_dead_phi dead_phis graph
end
