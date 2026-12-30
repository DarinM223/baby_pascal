open Normalize
module IntHashtbl = Utils.IntHashtbl
module NameHashtbl = Hashtbl.Make (struct
  include Name
  let equal n1 n2 = label n1 = label n2
  let hash n = Hashtbl.hash (label n)
end)
module RegHashtbl = Hashtbl.Make (struct
  include Target.Reg
  let equal (_, n1) (_, n2) = Name.(label n1 = label n2)
  let hash n = Hashtbl.hash (Name.label n)
end)
module IntSet = Utils.IntSet

type liveness = {
  live_in : Cfg.uid -> NameSet.t;
  live_out : Cfg.uid -> NameSet.t;
}
type a_orig = Cfg.uid -> Target.RegSet.t

let uid_of_label = function
  | None -> Cfg.entry_uid
  | Some (uid, _) -> uid

module Fact (Set : Set.S) = struct
  let fact () =
    let store = IntHashtbl.create Utils.hashtbl_size in
    {
      Flow.init_info = Set.empty;
      add_info = Set.union;
      changed = (fun ~before ~after -> Set.(cardinal after > cardinal before));
      skip_block = Fun.const false;
      get = IntHashtbl.find store;
      set = IntHashtbl.replace store;
    }
end
module NameFact = Fact (NameSet)
let name_fact = NameFact.fact
module RegFact = Fact (Target.RegSet)

let calc_a_orig graph : a_orig =
  let fact = RegFact.fact () in
  let handle_instruction instr a = Target.RegSet.union a (Target.defs instr) in
  let analysis =
    {
      Flow.BackwardAnalysis.first_in = (fun a _ -> a);
      middle_in = (fun a (Instruction instr) -> handle_instruction instr a);
      last_in = (fun _ _ -> Target.RegSet.empty);
    }
  in
  let analysis = (fact, analysis) in
  let _ = Flow.BackwardAnalysis.run analysis graph in
  fact.get

let calc_live graph : liveness =
  let liveness_fact = NameFact.fact () in
  let first_in a = function
    | Cfg.Entry -> a
    | Cfg.Label (_, info) -> NameSet.(diff a (of_list (List.map snd info.args)))
  in
  let handle_instruction instr a =
    NameSet.union
      (names_of_regs (Target.uses instr))
      (NameSet.diff a (names_of_regs (Target.defs instr)))
  in
  let calc_live_out = function
    | Cfg.Exit -> NameSet.empty
    | Cfg.Branch (_, (uid, _)) -> liveness_fact.get uid
    | Cfg.CBranch (instr, (uid1, _), (uid2, _)) ->
      handle_instruction instr
      @@ NameSet.union (liveness_fact.get uid1) (liveness_fact.get uid2)
    | Cfg.Return instr -> handle_instruction instr NameSet.empty
  in
  let liveness_analysis =
    {
      Flow.BackwardAnalysis.first_in;
      middle_in = (fun a (Instruction instr) -> handle_instruction instr a);
      last_in = Fun.const calc_live_out;
    }
  in
  let liveness_analysis = (liveness_fact, liveness_analysis) in
  let _ = Flow.BackwardAnalysis.run liveness_analysis graph in
  {
    live_in = liveness_fact.get;
    live_out =
      (fun uid -> calc_live_out @@ Cfg.last @@ fst @@ Cfg.focus uid graph);
  }

module InsertPhis = struct
  module Make
      (G : Graph.S with type label = int * string)
      (RegSet : Set.S with type elt = G.Target.reg)
      (RegHashtbl : Hashtbl.S with type key = G.Target.reg) =
  struct
    type a_orig = G.uid -> RegSet.t
    let insert_phis (fresh : G.Target.reg -> G.Target.reg)
        (test : G.uid -> G.Target.reg -> bool) (new_phis : G.uid RegHashtbl.t)
        (module Dom : Dominator.S with type label = G.label) (a_orig : a_orig)
        (graph : G.graph) =
      let defsites : G.uid RegHashtbl.t =
        RegHashtbl.create Utils.hashtbl_size
      in
      (* Maps each variable to a list of blocks where a new phi argument was
         created. `new_phi`s contains the actual new phi arguments although
         for initial SSA construction, the new phi argument is equal to
         the variable. *)
      let a_phi = RegHashtbl.create Utils.hashtbl_size in
      G.Blocks.iter
        (fun n _ ->
          RegSet.iter (fun a -> RegHashtbl.add defsites a n) (a_orig n))
        graph;
      let go_variable (a : G.Target.reg) _ graph =
        let go_frontier_node (worklist, graph) node_id =
          if
            (not (List.mem node_id (RegHashtbl.find_all a_phi a)))
            && test node_id a
          then begin
            let zblock, graph = G.focus node_id graph in
            let graph =
              match G.goto_start zblock with
              | G.Entry, _ -> failwith "Cannot add phi to entry block"
              | G.Label (l, i), tail ->
                let new_phi = fresh a in
                let zblock =
                  ( G.(First (Label (l, { i with args = new_phi :: i.args }))),
                    tail )
                in
                RegHashtbl.add new_phis new_phi node_id;
                G.unfocus (zblock, graph)
            in
            RegHashtbl.add a_phi a node_id;
            let worklist =
              if not (RegSet.mem a (a_orig node_id)) then
                IntSet.add node_id worklist
              else worklist
            in
            (worklist, graph)
          end
          else (worklist, graph)
        in
        let rec go_defsite worklist graph =
          if IntSet.is_empty worklist then graph
          else
            let n = IntSet.min_elt worklist in
            let worklist = IntSet.remove n worklist in
            let l = G.(block_label (zip (fst (focus n graph)))) in
            let df =
              l |> Dom.position_of_label
              |> Lazy.force Dom.dominator_frontier
              |> List.map (fun pos -> uid_of_label (Dom.label_of_position pos))
            in
            let worklist, graph =
              List.fold_left go_frontier_node (worklist, graph) df
            in
            go_defsite worklist graph
        in
        go_defsite (IntSet.of_list (RegHashtbl.find_all defsites a)) graph
      in
      RegHashtbl.fold go_variable defsites graph
  end
end

module InsertPhisCfg = InsertPhis.Make (Cfg) (Target.RegSet) (RegHashtbl)

let insert_phis_minimal dom a_orig graph =
  let new_phis = RegHashtbl.create Utils.hashtbl_size in
  InsertPhisCfg.insert_phis Fun.id (fun _ _ -> true) new_phis dom a_orig graph

let insert_phis_pruned (live : liveness) dom a_orig graph =
  let new_phis = RegHashtbl.create Utils.hashtbl_size in
  InsertPhisCfg.insert_phis Fun.id
    (fun y a -> NameSet.mem (snd a) (live.live_in y))
    new_phis dom a_orig graph

let rename_variables (module Dom : Dominator.S with type label = Cfg.label)
    graph =
  let ( let* ) = ( @@ ) in
  let count = NameHashtbl.create Utils.hashtbl_size in
  let stack = NameHashtbl.create Utils.hashtbl_size in
  let rec rename graph label children k =
    let zblock, graph =
      match label with
      | None -> Cfg.focus_entry graph
      | Some (uid, _) -> Cfg.focus uid graph
    in
    let first, tail = Cfg.goto_start zblock in
    let replace_use ((typ, use) : Target.reg) : Target.reg =
      let i = try NameHashtbl.find stack use with Not_found -> 0 in
      (typ, Name.update_index i use)
    in
    let replace_def ((typ, def) : Target.reg) : Target.reg =
      begin try NameHashtbl.replace count def (NameHashtbl.find count def + 1)
      with Not_found -> NameHashtbl.add count def 1
      end;
      let i = NameHashtbl.find count def in
      NameHashtbl.add stack def i;
      (typ, Name.update_index i def)
    in
    let rename_block_argument vardefs (def : Target.reg) =
      (NameSet.add (snd def) vardefs, replace_def def)
    in
    let rename_instruction vardefs (instr : Target.instr) =
      let instr =
        Target.map_uses
          (function
            | Reg reg -> Reg (replace_use reg)
            (* ignore global labels *)
            | Label (typ, ((-1, _) as l), args) -> Label (typ, l, args)
            | Label (typ, ((uid, _) as l), args) -> begin
              let first =
                if Some l = label then first
                else Cfg.first @@ fst @@ Cfg.focus uid graph
              in
              match first with
              | Cfg.Entry -> Label (typ, l, args)
              | Cfg.Label (_, args') ->
                (* handle call instructions to pass block parameters *)
                Label
                  ( typ,
                    l,
                    List.map (fun n -> Target.Reg (replace_use n)) args'.args )
              end
            | op -> op)
          instr
      in
      let vardefs = ref vardefs in
      let instr =
        Target.map_defs
          (function
            | Reg reg ->
              vardefs := NameSet.add (snd reg) !vardefs;
              Reg (replace_def reg)
            | op -> op)
          instr
      in
      (!vardefs, instr)
    in
    let rename_last vardefs = function
      | Cfg.Exit -> (vardefs, Cfg.Exit)
      | Cfg.Branch (instr, label) ->
        let vardefs, instr = rename_instruction vardefs instr in
        (vardefs, Cfg.Branch (instr, label))
      | Cfg.CBranch (instr, l1, l2) ->
        let vardefs, instr = rename_instruction vardefs instr in
        (vardefs, Cfg.CBranch (instr, l1, l2))
      | Cfg.Return instr ->
        let vardefs, instr = rename_instruction vardefs instr in
        (vardefs, Cfg.Return instr)
    in
    let vardefs, first =
      match first with
      | Cfg.Entry -> (NameSet.empty, first)
      | Cfg.Label (l, args) ->
        let vardefs, args' =
          List.fold_right
            (fun arg (vardefs, args) ->
              let vardefs, arg = rename_block_argument vardefs arg in
              (vardefs, arg :: args))
            args.args (NameSet.empty, [])
        in
        (vardefs, Cfg.Label (l, { args with args = args' }))
    in
    let rec go_tail vardefs tail k =
      match tail with
      | Cfg.Tail (Cfg.Instruction instr, rest) ->
        let vardefs, instr = rename_instruction vardefs instr in
        let* vardefs, rest = go_tail vardefs rest in
        k (vardefs, Cfg.Tail (Cfg.Instruction instr, rest))
      | Cfg.Last l ->
        let vardefs, l = rename_last vardefs l in
        k (vardefs, Cfg.Last l)
    in
    let* vardefs, tail = go_tail vardefs tail in
    let graph = Cfg.unfocus ((Cfg.First first, tail), graph) in
    let rec go_children graph children k =
      match children with
      | child :: rest ->
        let* graph = walk graph child in
        go_children graph rest k
      | [] -> k graph
    in
    let* graph = go_children graph children in
    NameSet.iter (NameHashtbl.remove stack) vardefs;
    k graph
  and walk graph tree k =
    match tree with
    | Dom.Node (_, l, children) -> rename graph l children k
    | Dom.Leaf (_, l) -> rename graph l [] k
  in
  walk graph (Lazy.force Dom.dominator_tree) (fun a -> a)
