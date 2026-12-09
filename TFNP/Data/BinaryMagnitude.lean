import PTime.Compile
import Mathlib.Tactic

/-! # Binary magnitude ticks and exponentiation by a unary clock -/

namespace TFNP.LinearSystem

def magnitudeWidth (n : Nat) : List Unit :=
  if n = 0 then [] else () :: magnitudeWidth (n / 2)
termination_by n

theorem magnitudeWidth_spec (n : Nat) : n < 2^(magnitudeWidth n).length := by
  rw [magnitudeWidth]
  split
  · simp_all
  · rw [List.length_cons, Nat.pow_succ]
    have smaller := magnitudeWidth_spec (n / 2)
    omega
termination_by n

end TFNP.LinearSystem

namespace TFNP.LinearFixpoint

def powerFor (input : Nat × List Unit) : Nat :=
  let (base,ticks) := input
  (ticks.map fun _ => base).prod

theorem powerFor_eq (base : Nat) (ticks : List Unit) : powerFor (base,ticks) = base^ticks.length := by
  induction ticks with
  | nil => rfl
  | cons tick tail ih =>
    change base * powerFor (base,tail) = base^(tail.length+1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

ptime_compile powerFor

end TFNP.LinearFixpoint
