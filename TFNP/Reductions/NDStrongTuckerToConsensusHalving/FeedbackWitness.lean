import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Feedback
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Orientation

/-! # Extracting opposite signs from the feedback agents -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

private theorem sum_partition {α : Type} (xs : List α) (test : α → Bool) (value : α → Rat) :
    ((xs.filter test).map value).sum + ((xs.filter (fun a => !test a)).map value).sum = (xs.map value).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases h : test a <;> simp [h] at * <;> linarith

theorem Layout.feedbackWitness {layout : Layout} {epsilon : Rational} {cuts : List Rational} {output : Nat}
    (dimensionsPositive : 0 < layout.dimensions) (outputFits : output < layout.gates)
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5)
    (ordered : orderedCuts Rational.zero cuts = true)
    (many : 2 * layout.dimensions ≤ (layout.reliableCopies cuts).length)
    (pure : ∀ copy ∈ layout.reliableCopies cuts,
      ∃ bit, signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts) = signValue bit)
    (balance : balanced epsilon cuts (layout.feedbackAgent output) = true) :
    ∀ bit : Bool, ∃ copy ∈ layout.reliableCopies cuts,
      signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts) = signValue bit := by
  let copies := List.range layout.copies
  let test (copy : Nat) : Bool := (layout.scaleCuts cuts).countP (layout.copyContains copy) ≤ 2 * layout.gates
  let value (copy : Nat) := signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts)
  let good := (copies.filter test).map value
  let bad := (copies.filter (fun copy => !test copy)).map value
  have orderedCount : good.length + bad.length = layout.copies := by
    have complement : (fun a => decide (¬ test a = true)) = fun a => !test a := by
      funext a
      cases test a <;> rfl
    simpa only [good, bad, List.length_map, copies, List.countP_eq_length_filter, List.length_range, complement] using
      (copies.length_eq_countP_add_countP test).symm
  have badCount : bad.length ≤ layout.dimensions := by
    have goodMany : 2 * layout.dimensions ≤ good.length := by
      simpa only [good, List.length_map, copies, test, Layout.reliableCopies] using many
    dsimp only [Layout.copies] at orderedCount
    omega
  have goodSigns : ∀ s ∈ good, s = 1 ∨ s = -1 := by
    intro s mem
    obtain ⟨copy, cm, rfl⟩ := List.mem_map.mp mem
    obtain ⟨bit, sign⟩ := pure copy cm
    cases bit <;> simp_all [value, signValue]
  have badBounds : ∀ s ∈ bad, -1 ≤ s ∧ s ≤ 1 := by
    intro s mem
    obtain ⟨copy, _, rfl⟩ := List.mem_map.mp mem
    exact signedUnit_bounds _ _ (layout.scaledCuts_ordered ordered)
  have balance' := layout.feedback_balance (Nat.mul_pos (by decide : 0 < 3) dimensionsPositive) outputFits epsilonPos ordered balance
  have cutBound : |good.sum + bad.sum| ≤ (3 * (layout.dimensions : Rat)) * epsilon.toRat := by
    rw [show good.sum + bad.sum = (copies.map value).sum from sum_partition copies test value]
    simpa only [copies, value, Layout.copies, Nat.cast_mul, Nat.cast_ofNat] using balance'
  obtain ⟨pos, neg⟩ := feedback_covers_signs dimensionsPositive small good bad orderedCount badCount goodSigns badBounds cutBound
  intro bit
  have found : signValue bit ∈ good := by
    cases bit
    · exact neg
    · exact pos
  obtain ⟨copy, belongs, eq⟩ := List.mem_map.mp found
  exact ⟨copy, belongs, eq⟩

theorem signValue_injective : Function.Injective signValue := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [signValue] at h

theorem signValue_mul_orientation (orientation bit : Bool) :
    signValue orientation * signValue bit = signValue (orientedBit orientation bit) := by
  cases orientation <;> cases bit <;> norm_num [orientedBit, signValue]

end TFNP.NDStrongTucker
