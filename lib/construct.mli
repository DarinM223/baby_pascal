val name_fact : unit -> Normalize.NameSet.t Normalize.Flow.fact
type liveness = {
  live_in : Normalize.Cfg.uid -> Normalize.NameSet.t;
  live_out : Normalize.Cfg.uid -> Normalize.NameSet.t;
}
type a_orig = Normalize.Cfg.uid -> Normalize.Target.RegSet.t
val calc_a_orig : Normalize.Cfg.graph -> a_orig
val calc_live : Normalize.Cfg.graph -> liveness

module InsertPhis : sig
  module Make : functor
    (G : Graph.S)
    (RegSet : Set.S with type elt = G.Target.reg)
    (RegHashtbl : Hashtbl.S with type key = G.Target.reg)
    -> sig
    type a_orig = G.uid -> RegSet.t
    val insert_phis :
      (G.Target.reg -> G.Target.reg) ->
      (G.uid -> RegHashtbl.key -> bool) ->
      G.uid RegHashtbl.t ->
      (module Dominator.S with type label = G.label) ->
      a_orig ->
      G.graph ->
      G.graph
  end
end

val insert_phis_minimal :
  (module Dominator_intf.S with type label = Normalize.Cfg.label) ->
  a_orig ->
  Normalize.Cfg.graph ->
  Normalize.Cfg.graph
val insert_phis_pruned :
  liveness ->
  (module Dominator.S with type label = Normalize.Cfg.label) ->
  a_orig ->
  Normalize.Cfg.graph ->
  Normalize.Cfg.graph
val rename_variables :
  (module Dominator.S with type label = Normalize.Cfg.label) ->
  Normalize.Cfg.graph ->
  Normalize.Cfg.graph
