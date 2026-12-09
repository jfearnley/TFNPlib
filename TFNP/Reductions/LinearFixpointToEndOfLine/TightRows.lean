import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledSample
import TFNP.Data.RationalArithmetic

/-!
# Select rows with small residual

The residual numerators share a denominator. Compare absolute residuals
with the bottom of the empty slack band to select the active rows.
-/

namespace TFNP.LinearSystem

def residualRationals (input : Nat × List Int) : List Rational :=
  input.2.map fun value => (⟨value, input.1⟩ : Rational).normalize

def tightRows (input : Nat × List Int × Rational) : List Nat :=
  let (den, residuals, threshold) := input
  residuals.zipIdx.filterMap fun (value, i) =>
    if (⟨Int.ofNat value.natAbs, den⟩ : Rational).le threshold then some i else none

theorem residualRationals_valid (den : Nat) (values : List Int) (q : Rational)
    (present : q ∈ residualRationals (den, values)) : q.valid = true := by
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp present
  exact Rational.normalize_valid _

theorem residualRationals_value (den : Nat) (values : List Int) :
    (residualRationals (den, values)).map Rational.toRat = values.map (fun v => Rat.divInt v den) := by
  unfold residualRationals
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply, Rational.normalize_toRat]
  rfl

private theorem abs_le_iff (den : Nat) (value : Int) (threshold : Rational)
    (denPos : 0 < den) (thresholdPos : 0 < threshold.denominator) :
    (⟨Int.ofNat value.natAbs, den⟩ : Rational).le threshold = true ↔
      |Rat.divInt value den| ≤ threshold.toRat := by
  rw [Rational.le_iff_of_pos denPos thresholdPos, Rational.toRat_eq_div, Rat.divInt_eq_div, abs_div]
  change ((value.natAbs : Int) : Rat) / (den : Rat) ≤ threshold.toRat ↔
    |(value : Rat)| / |(den : Rat)| ≤ threshold.toRat
  rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (show (0 : Rat) ≤ (den : Rat) from Nat.cast_nonneg den)]

theorem tightRows_mem (den : Nat) (residuals : List Int) (threshold : Rational)
    (denPos : 0 < den) (thresholdPos : 0 < threshold.denominator) (i : Nat) :
    i ∈ tightRows (den, residuals, threshold) ↔
      ∃ hi : i < residuals.length, |Rat.divInt residuals[i] den| ≤ threshold.toRat := by
  simp only [tightRows, List.mem_filterMap]
  constructor
  · rintro ⟨⟨value, j⟩, present, selected⟩
    split at selected
    · rename_i near
      obtain rfl := Option.some.inj selected
      obtain ⟨hi, same⟩ := List.mem_zipIdx' present
      change (⟨Int.ofNat value.natAbs, den⟩ : Rational).le threshold = true at near
      rw [same] at near
      exact ⟨hi, (abs_le_iff _ _ _ denPos thresholdPos).mp near⟩
    · cases selected
  · rintro ⟨hi, near⟩
    refine ⟨(residuals[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), ?_⟩
    have accepted := (abs_le_iff _ _ _ denPos thresholdPos).mpr near
    simp only [accepted, ↓reduceIte]

ptime_compile residualRationals
ptime_compile tightRows

end TFNP.LinearSystem
