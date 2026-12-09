import TFNP.Reductions.LinearFixpointToEndOfLine.LinearTracePrecision
import TFNP.Reductions.LinearFixpointToEndOfLine.LinearSystem

/-! # Common denominator and signed range for scaled linear evaluation -/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

def traceScale (c : Circuit) (mesh : Nat) : Nat :=
  (mesh * literalDenominatorProduct c)^c.gates.length

def traceModulus (c : Circuit) (mesh : Nat) : Nat :=
  2 * traceScale c mesh * 2^((c.measure+c.gates.length)*c.gates.length)

theorem traceScale_pos (c : Circuit) (valid : c.valid = true) (mesh : Nat) (positive : 0 < mesh) :
    0 < traceScale c mesh :=
  Nat.pow_pos (Nat.mul_pos positive (literalDenominatorProduct_pos c valid))

theorem linearTrace_scaled (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (point : List Rational) (width : point.length = c.inputs.length)
    (unit : point.all inUnit = true) (mesh : Nat) (positive : 0 < mesh)
    (inputDivides : ∀ q ∈ point, q.denominator ∣ mesh)
    (q : Rational) (inEvaluation : q ∈ c.evaluate point) :
    ∃ z : Int, q.toRat = Rat.divInt z (traceScale c mesh) ∧ 2*z.natAbs < traceModulus c mesh+1 := by
  obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp inEvaluation
  have index : i < c.gates.length := by simpa only [Circuit.evaluate, evaluateGates_length] using inside
  have precise := Circuit.linearTrace_precision c valid linear point width unit mesh inputDivides i index
  have readEq : read (c.evaluate point) i = q := by
    rw [RationalCircuit.read, List.getElem?_eq_getElem inside, Option.getD_some, same]
  rw [readEq] at precise
  let D := traceScale c mesh
  let z := scaleToInteger D q.toRat
  have scaled := scaleToInteger_correct D q.toRat precise.2.1
  have positiveD : 0 < D := traceScale_pos c valid mesh positive
  have denPos : (0 : Rat) < D := by exact_mod_cast positiveD
  have zRat : (z : Rat) = (D : Rat) * q.toRat := scaled
  refine ⟨z, ?_, ?_⟩
  · rw [Rat.divInt_eq_div, Int.cast_natCast, zRat, mul_comm, mul_div_cancel_right₀ _ denPos.ne']
  · have bound : (z.natAbs : Rat) ≤ (D : Rat) * (2 : Rat)^((c.measure+c.gates.length)*c.gates.length) := by
      rw [Nat.cast_natAbs, Int.cast_abs, zRat, abs_mul, abs_of_pos denPos]
      exact mul_le_mul_of_nonneg_left precise.2.2 denPos.le
    have rawBound : z.natAbs ≤ D * 2^((c.measure+c.gates.length)*c.gates.length) := by exact_mod_cast bound
    have twice := Nat.mul_le_mul_left 2 rawBound
    change 2*z.natAbs < 2*D*2^((c.measure+c.gates.length)*c.gates.length)+1
    simp only [Nat.mul_assoc]
    omega

end TFNP.LinearFixpoint
