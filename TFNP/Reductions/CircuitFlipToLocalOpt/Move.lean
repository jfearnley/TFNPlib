import TFNP.Problems.CircuitFlip

/-! # A descending move for CircuitFlip -/

namespace TFNP.CircuitFlip

open PTime.Encoding

def next (input : Instance × Bits) : Bits :=
  let (c, v) := input
  let value := cost c v
  ((indexedNeighbors v).find? fun w => cost c w < value).getD v

theorem next_length (c : Instance) (v : Bits) : (next (c, v)).length = v.length := by
  simp only [next, indexedNeighbors_eq]
  cases found : (neighbors v).find? (fun w => decide (cost c w < cost c v)) with
  | none => rfl
  | some w => exact mem_neighbors_length (List.mem_of_find?_eq_some found)

theorem next_optimal (c : Instance) (v : Bits) (fixed : cost c v ≤ cost c (next (c, v))) :
    ∀ w ∈ neighbors v, cost c v ≤ cost c w := by
  simp only [next, indexedNeighbors_eq] at fixed
  cases found : (neighbors v).find? (fun w => decide (cost c w < cost c v)) with
  | none =>
    intro w present
    have normal := (List.find?_eq_none.mp found) w present
    simpa using normal
  | some w =>
    have lower := of_decide_eq_true (List.find?_some (p := fun u => decide (cost c u < cost c v)) found)
    have higher : cost c v ≤ cost c w := by simpa [found] using fixed
    exact False.elim (Nat.not_lt_of_ge higher lower)

ptime_compile next

end TFNP.CircuitFlip
