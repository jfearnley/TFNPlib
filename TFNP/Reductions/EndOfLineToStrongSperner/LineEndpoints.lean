import TFNP.Reductions.EndOfLineToLeaf.Correctness

/-! # Read an EndOfLine answer from an endpoint of the retained arcs -/

namespace TFNP.EndOfLine

open EndOfLineToLeaf (active incoming inverseAt)

theorem readySource (x : Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true) :
    active x x.zero = true ∧ incoming x x.zero = false := by
  have checks := valid
  simp only [Instance.valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at checks
  have successor := checks.2
  have predecessor := checks.1.2
  simp [active,incoming,inverse,successor,predecessor]

theorem zero_of_failed_inverse (x : Instance) (valid : x.valid = true) (failed : inverseAt x x.zero = false) :
    IsSolution x (.vertex x.zero) := by
  have broken : x.predecessor.eval (x.successor.eval x.zero) ≠ x.zero := by
    simpa [inverseAt] using failed
  have width : x.zero.length = x.successor.inputWidth := x.successor.zero_length
  simp [IsSolution,check,valid,broken,width]

theorem solution_of_retained_endpoint (x : Instance) (v : Bits) (valid : x.valid = true)
    (width : v.length = x.successor.inputWidth) (other : v ≠ x.zero)
    (degree : active x v ≠ incoming x v) : IsSolution x (.vertex v) := by
  by_contra invalid
  have both : x.predecessor.eval (x.successor.eval v) = v ∧
      x.successor.eval (x.predecessor.eval v) = v := by
    simpa [IsSolution,check,valid,width,other,not_or] using invalid
  apply degree
  have loops : x.successor.eval v = v ↔ x.predecessor.eval v = v := by
    constructor
    · intro eq
      simpa only [eq] using both.1
    · intro eq
      simpa only [eq] using both.2
  simp [active,inverseAt,incoming,both.1,both.2,loops]

end TFNP.EndOfLine
