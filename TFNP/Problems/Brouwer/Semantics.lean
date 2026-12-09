import TFNP.Problems.Brouwer
import TFNP.Data.Circuit.RationalTrace.Values

/-! # Mathematical interpretation of checked Brouwer witnesses -/

namespace TFNP.Brouwer

open RationalCircuit ContinuousLocalOpt

theorem absoluteDifference_pos {a b : Rational}
    (aPos : 0 < a.denominator) (bPos : 0 < b.denominator) :
    0 < (absoluteDifference a b).denominator := Rational.subRaw_pos aPos bPos

theorem absoluteDifference_toRat {a b : Rational}
    (aPos : 0 < a.denominator) (bPos : 0 < b.denominator) :
    (absoluteDifference a b).toRat = |a.toRat - b.toRat| := by
  let d := a.subRaw b
  rw [← Rational.subRaw_toRat aPos bPos]
  change (⟨Int.ofNat d.numerator.natAbs, d.denominator⟩ : Rational).toRat = |d.toRat|
  rw [Rational.toRat_eq_div, Rational.toRat_eq_div d, abs_div,
    abs_of_nonneg (show 0 ≤ (d.denominator : Rat) from Nat.cast_nonneg _)]
  change (d.numerator.natAbs : Rat) / d.denominator = _
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem Sample.checked {x : Instance} {sample : Sample} (accepted : sample.check x = true) :
    sample.point.length = x.circuit.inputs.length ∧
      sample.point.all inUnit = true ∧
      (∀ q ∈ sample.point, q.denominator ∣ x.mesh) ∧
      sample.trace = x.circuit.evaluate sample.point := by
  simp only [Sample.check, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true] at accepted
  exact ⟨accepted.1.1, List.all_eq_true.mpr (fun q h => (accepted.1.2 q h).1),
    fun q h => Nat.dvd_iff_mod_eq_zero.mpr (accepted.1.2 q h).2, checkTrace_unique accepted.2⟩

private theorem read_cube_pos {point : List Rational} (cube : point.all inUnit = true) (i : Nat) :
    0 < (read point i).denominator := by
  cases found : point[i]? with
  | none => simp [RationalCircuit.read, found, Rational.zero]
  | some q =>
    have unit := (List.all_eq_true.mp cube) q (List.mem_of_getElem? found)
    simpa only [RationalCircuit.read, found, Option.getD_some] using
      ((Rational.valid_iff q).mp ((inUnit_iff q).mp unit).1).1

private theorem output_pos (c : Circuit) (p : List Rational) (i : Nat) :
    0 < (onOutput c (c.evaluate p) i).denominator :=
  ((Rational.valid_iff _).mp (clamp_valid (c.evaluated_read_valid _ _))).1

theorem approximate_iff (x : Instance) (sample : Sample) (accepted : sample.check x = true)
    (epsilonPos : 0 < x.epsilon.denominator) : approximate x sample = true ↔
      ∀ i < x.circuit.inputs.length,
        |(onOutput x.circuit (x.circuit.evaluate sample.point) i).toRat - (read sample.point i).toRat| ≤
          x.epsilon.toRat := by
  obtain ⟨_, cube, _, trace⟩ := sample.checked accepted
  simp only [approximate, List.all_eq_true, List.mem_range, trace]
  apply forall_congr'
  intro i
  rw [Rational.le_iff_of_pos (absoluteDifference_pos (output_pos ..) (read_cube_pos cube i)) epsilonPos,
    absoluteDifference_toRat (output_pos ..) (read_cube_pos cube i)]

theorem violatesLipschitz_iff (x : Instance) (left right : Sample) (axis : Nat)
    (checkedLeft : left.check x = true) (checkedRight : right.check x = true) :
    violatesLipschitz x left right axis = true ↔
      axis < x.circuit.outputs.length ∧ ∀ i < x.circuit.inputs.length,
        (x.lipschitz : Rat) * |(read left.point i).toRat - (read right.point i).toRat| <
          |(onOutput x.circuit (x.circuit.evaluate left.point) axis).toRat -
            (onOutput x.circuit (x.circuit.evaluate right.point) axis).toRat| := by
  obtain ⟨_, leftCube, _, leftTrace⟩ := left.checked checkedLeft
  obtain ⟨_, rightCube, _, rightTrace⟩ := right.checked checkedRight
  let p := onOutput x.circuit (x.circuit.evaluate left.point) axis
  let q := onOutput x.circuit (x.circuit.evaluate right.point) axis
  let scale : Rational := ⟨Int.ofNat x.lipschitz, 1⟩
  have scalePos : 0 < scale.denominator := by change 0 < 1; decide
  have scaleValue : scale.toRat = (x.lipschitz : Rat) := by
    rw [Rational.toRat_eq_div]
    change ((x.lipschitz : Int) : Rat) / (1 : Nat) = _
    simp only [Int.cast_natCast, Nat.cast_one, div_one]
  simp only [violatesLipschitz, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', leftTrace, rightTrace]
  apply and_congr_right'
  apply forall_congr'
  intro i
  have gapPos := absoluteDifference_pos (output_pos x.circuit left.point axis) (output_pos x.circuit right.point axis)
  have gapValue := absoluteDifference_toRat (output_pos x.circuit left.point axis) (output_pos x.circuit right.point axis)
  have pointPos := absoluteDifference_pos (read_cube_pos leftCube i) (read_cube_pos rightCube i)
  have pointValue := absoluteDifference_toRat (read_cube_pos leftCube i) (read_cube_pos rightCube i)
  let distance := absoluteDifference (read left.point i) (read right.point i)
  have comparison : (absoluteDifference p q).le (scale.mulRaw distance) = true ↔ _ :=
    Rational.le_iff_of_pos gapPos (Rational.mulRaw_pos scalePos pointPos)
  change (_ → (absoluteDifference p q).le (scale.mulRaw distance) = false) ↔ _
  rw [← Bool.not_eq_true, comparison, not_le, Rational.mulRaw_toRat, scaleValue]
  change (_ → _ * (absoluteDifference _ _).toRat <
    (absoluteDifference (onOutput _ _ _) (onOutput _ _ _)).toRat) ↔ _
  rw [pointValue, gapValue]

end TFNP.Brouwer
