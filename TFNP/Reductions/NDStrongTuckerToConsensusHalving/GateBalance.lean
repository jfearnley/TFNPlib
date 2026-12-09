import Mathlib.Tactic

/-! # The local mass inequalities for the Consensus Halving gates

Each gate occupies three unit intervals. The left and right intervals
carry the agent's output-independent mass, and the center encodes the
output sign. For a gate with one cut, the coordinates below use the
sign at the left end as the positive orientation.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Claims 6 and 7 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011#page=22).
-/

namespace TFNP.NDStrongTucker

def signValue (bit : Bool) : Rat := if bit then 1 else -1

/-- Difference of positive and negative lengths in a unit interval
when the sign before the unique cut is positive. -/
def unitDifference (left cut : Rat) : Rat := 2 * min 1 (max 0 (cut - left)) - 1

theorem unitDifference_bounds (left cut : Rat) : -1 ≤ unitDifference left cut ∧ unitDifference left cut ≤ 1 := by
  have lo : 0 ≤ min 1 (max 0 (cut - left)) := le_min (by norm_num) (le_max_left ..)
  have hi : min 1 (max 0 (cut - left)) ≤ 1 := min_le_left ..
  unfold unitDifference
  constructor <;> linarith

theorem unitDifference_before {left cut : Rat} (before : cut ≤ left) : unitDifference left cut = -1 := by
  simp [unitDifference, max_eq_left (sub_nonpos.mpr before)]

theorem unitDifference_after {left cut : Rat} (after : left + 1 ≤ cut) : unitDifference left cut = 1 := by
  have past : 1 ≤ cut - left := by linarith
  norm_num [unitDifference, min_eq_left (past.trans (le_max_right ..))]

theorem noCut_not_impossible {epsilon input : Rat} (small : epsilon < 1 / 3)
    (inputBounds : -1 ≤ input ∧ input ≤ 1) (sign : Bool)
    (balance : |2 * signValue sign + input| ≤ 3 * epsilon) : False := by
  obtain ⟨lower, upper⟩ := abs_le.mp balance
  cases sign <;> simp [signValue] at lower upper <;> linarith

theorem noCut_nand_impossible {epsilon a b : Rat} (small : epsilon < 1 / 5)
    (aBounds : -1 ≤ a ∧ a ≤ 1) (bBounds : -1 ≤ b ∧ b ≤ 1) (sign : Bool)
    (balance : |3 * signValue sign + a + b| ≤ 5 * epsilon) : False := by
  obtain ⟨lower, upper⟩ := abs_le.mp balance
  cases sign <;> simp [signValue] at lower upper <;> linarith

theorem not_of_oneCut {epsilon cut : Rat} (small : epsilon < 1 / 3) (input : Bool)
    (balance : |unitDifference 0 cut + unitDifference 2 cut + signValue input| ≤ 3 * epsilon) :
    unitDifference 1 cut = signValue (!input) := by
  obtain ⟨lower, upper⟩ := abs_le.mp balance
  cases input with
  | true =>
    have left : cut ≤ 1 := by
      by_contra! past
      rw [unitDifference_after (left := 0) (cut := cut) (by linarith)] at upper
      have right := (unitDifference_bounds 2 cut).1
      simp [signValue] at upper
      linarith
    simp [unitDifference_before left, signValue]
  | false =>
    have right : 2 ≤ cut := by
      by_contra! before
      rw [unitDifference_before before.le] at lower
      have left := (unitDifference_bounds 0 cut).2
      simp [signValue] at lower
      linarith
    rw [unitDifference_after (by linarith)]
    rfl

theorem nand_of_oneCut {epsilon cut : Rat} (small : epsilon < 1 / 5) (a b : Bool)
    (balance : |unitDifference 0 cut + 2 * unitDifference 2 cut + signValue a + signValue b| ≤ 5 * epsilon) :
    unitDifference 1 cut = signValue (!(a && b)) := by
  obtain ⟨lower, upper⟩ := abs_le.mp balance
  by_cases positive : (a && b) = true
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp positive
    have left : cut ≤ 1 := by
      by_contra! past
      rw [unitDifference_after (left := 0) (cut := cut) (by linarith)] at upper
      have right := (unitDifference_bounds 2 cut).1
      simp [signValue, ha, hb] at upper
      linarith
    simp [positive, unitDifference_before left, signValue]
  · have inputs : signValue a + signValue b ≤ 0 := by cases a <;> cases b <;> simp_all [signValue]
    have right : 2 ≤ cut := by
      by_contra! before
      rw [unitDifference_before before.le] at lower
      have left := (unitDifference_bounds 0 cut).2
      linarith
    rw [unitDifference_after (by linarith), Bool.eq_false_iff.mpr positive]
    rfl

end TFNP.NDStrongTucker
