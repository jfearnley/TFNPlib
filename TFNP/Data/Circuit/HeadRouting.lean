import TFNP.Data.Circuit.MachineWindow
import TFNP.Data.Circuit.OneHot

/-! # Moving one-hot head bits with saturated routing -/

namespace TFNP.MachineWindow

open BooleanCircuit

def headRoutes (ports : List Unit) (left right : Bool) : List Nat :=
  (List.range ports.length).map fun i =>
    if left then i-1 else if right then min (ports.length-1) (i+1) else i

def headMove (input : List Unit × Bool × Bool) : BooleanCircuit :=
  let (ports,left,right) := input
  routingCircuit (headRoutes ports left right,ports)

private theorem slideHead_leftRight {n : Nat} (position : Fin (n+1)) (move : SignType) :
    (slideHead position move).val =
      if (move.cast : Int) < 0 then position.val-1
      else if (0 : Int) < move.cast then min n (position.val+1) else position.val := by
  have inside := position.isLt
  cases move <;> simp [slideHead, SignType.cast] <;> omega

theorem headMove_correct {n : Nat} (ports : List Unit) (width : ports.length = n+1)
    (position : Fin (n+1)) (move : SignType) :
    let c := headMove (ports,decide ((move.cast : Int) < 0),decide (0 < (move.cast : Int)))
    c.valid = true ∧ c.eval (oneHot (n+1) position.val) = oneHot (n+1) (slideHead position move).val := by
  let left := decide ((move.cast : Int) < 0)
  let right := decide (0 < (move.cast : Int))
  let routes := headRoutes ports left right
  have routeWidth : routes.length = ports.length := by simp [routes,headRoutes]
  have lookup : routes[position.val]? = some (slideHead position move).val := by
    have inside : position.val < routes.length := by rw [routeWidth,width]; exact position.isLt
    rw [List.getElem?_eq_getElem inside]
    simp only [routes, headRoutes, List.getElem_map, List.getElem_range, left, right, width,
      Nat.add_sub_cancel, decide_eq_true_eq, slideHead_leftRight]
  refine ⟨routingCircuit_valid _ _, ?_⟩
  change (routingCircuit (routes,ports)).eval (oneHot (n+1) position.val) =
    oneHot (n+1) (slideHead position move).val
  have routed := routingCircuit_oneHot routes ports position.val (slideHead position move).val lookup
  rwa [routeWidth,width] at routed

ptime_compile headMove

end TFNP.MachineWindow
