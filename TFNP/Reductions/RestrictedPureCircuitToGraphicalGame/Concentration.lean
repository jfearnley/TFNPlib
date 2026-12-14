import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.GadgetFamilies

/-! # Concentration of a population of independently mixing players -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame BernoulliCount

def passChance (ps : List Rat) (threshold : Rat) : Rat :=
  expect ps (fun votes => indicator (passes ps.length threshold votes))

theorem passChance_unit (ps : List Rat) (threshold : Rat)
    (unit : ∀ p ∈ ps, Polymatrix.InUnit p) : Polymatrix.InUnit (passChance ps threshold) := by
  constructor
  · rw [← expect_const ps 0]
    apply expect_mono ps unit
    intro k _
    cases passes ps.length threshold k <;> norm_num [indicator]
  · rw [← expect_const ps 1]
    apply expect_mono ps unit
    intro k _
    cases passes ps.length threshold k <;> norm_num [indicator]

theorem majority_eq_passes (width votes : Nat) : majority width votes = passes width (1 / 2) votes := by
  unfold majority passes
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (width < 2 * votes) ↔ _
  have cast : width < 2 * votes ↔ (width : Rat) < 2 * (votes : Rat) := by exact_mod_cast Iff.rfl
  rw [cast]
  constructor <;> intro h <;> linarith

theorem expect_not_pass (ps : List Rat) (threshold : Rat) :
    expect ps (fun votes => indicator (!passes ps.length threshold votes)) = 1 - passChance ps threshold := by
  have total : expect ps (fun votes => indicator (!passes ps.length threshold votes)) +
      passChance ps threshold = 1 := by
    rw [passChance, ← expect_add, ← expect_const ps 1]
    apply expect_congr
    intro k _
    cases passes ps.length threshold k <;> norm_num [indicator]
  linarith

private theorem voteBound (ps : List Rat) {margin : Rat} (pos : 0 < margin)
    (enough : 2 ≤ (ps.length : Rat) * margin^3) (event : Nat → Bool)
    (unit : ∀ p ∈ ps, Polymatrix.InUnit p)
    (tail : ∀ k ≤ ps.length, event k = true →
      margin * ps.length / 2 ≤ |(k : Rat) - ps.sum|) :
    expect ps (fun k => indicator (event k)) ≤ margin / 2 := by
  have width : 0 < (ps.length : Rat) := by
    by_contra! zero
    have eq := le_antisymm zero (Nat.cast_nonneg _)
    rw [eq, zero_mul] at enough
    norm_num at enough
  have distance : 0 < margin * ps.length / 2 := div_pos (mul_pos pos width) (by norm_num)
  have bound := expect_event_le ps event unit distance tail
  have muL : 0 < 4 * (margin * ps.length / 2)^2 := mul_pos (by norm_num) (pow_pos distance _)
  refine bound.trans ((div_le_iff₀ muL).mpr ?_)
  have scaled := mul_le_mul_of_nonneg_left enough (div_nonneg width.le (by norm_num : (0 : Rat) ≤ 2))
  convert scaled using 1 <;> ring

theorem passChance_low (ps : List Rat) {margin threshold : Rat} (pos : 0 < margin)
    (enough : 2 ≤ (ps.length : Rat) * margin^3) (unit : ∀ p ∈ ps, Polymatrix.InUnit p)
    (mean : ps.sum ≤ threshold * ps.length - margin * ps.length / 2) :
    passChance ps threshold ≤ margin / 2 := by
  apply voteBound ps pos enough _ unit
  intro k _ wins
  have step : threshold * ps.length < (k : Rat) := of_decide_eq_true wins
  exact (show margin * ps.length / 2 ≤ (k : Rat) - ps.sum by linarith).trans (le_abs_self _)

theorem passChance_high (ps : List Rat) {margin threshold : Rat} (pos : 0 < margin)
    (enough : 2 ≤ (ps.length : Rat) * margin^3) (unit : ∀ p ∈ ps, Polymatrix.InUnit p)
    (mean : threshold * ps.length + margin * ps.length / 2 ≤ ps.sum) :
    1 - margin / 2 ≤ passChance ps threshold := by
  have bound := voteBound ps pos enough (fun k => !passes ps.length threshold k) unit (by
    intro k _ loses
    have step : (k : Rat) ≤ threshold * ps.length := by
      apply le_of_not_gt
      intro wins
      have yes : passes ps.length threshold k = true := decide_eq_true wins
      simp [yes] at loses
    exact (show margin * ps.length / 2 ≤ -((k : Rat) - ps.sum) by linarith).trans (neg_le_abs _))
  rw [expect_not_pass] at bound
  linarith

theorem sum_le_width (ps : List Rat) (a : Rat) (bound : ∀ p ∈ ps, p ≤ a) :
    ps.sum ≤ a * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := bound p (by simp)
    have tail := ih (fun q inTail => bound q (List.mem_cons_of_mem _ inTail))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith

theorem width_le_sum (ps : List Rat) (a : Rat) (bound : ∀ p ∈ ps, a ≤ p) :
    a * ps.length ≤ ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := bound p (by simp)
    have tail := ih (fun q inTail => bound q (List.mem_cons_of_mem _ inTail))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith

end TFNP.RestrictedPureCircuitToGraphicalGame
