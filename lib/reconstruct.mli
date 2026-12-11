(** SSA reconstruction from the paper "A New Algorithm for Scalar Register
    Promotion Based on SSA Form" *)

module type Target = sig
  include Deadcode.Target
  module RegHashtbl : Hashtbl.S with type key = reg
  val subst_reg_operand : (reg -> reg) -> operand -> operand
end

module Make : functor
  (Target : Target)
  (G : module type of Graph.Make (Target))
  (_ : Dominator.S with type label = G.label and type uid = G.uid)
  -> sig
  val compute_reaching_def :
    Target.RegSet.t -> G.graph -> G.head -> Target.reg * G.uid option
  val reconstruct :
    (G.uid -> Target.reg -> bool) ->
    (unit -> Target.reg) ->
    G.uid * Target.reg ->
    (G.uid * Target.reg) list ->
    G.graph ->
    G.graph
end
