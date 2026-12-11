import TFNP.Reductions.RePolymatrixToReBimatrix.EquilibriumMass

/-!
# Payoff comparisons after conditioning on primary pairs

Appendix B.4 compares the weighted interactions in the bimatrix game
with the unweighted interactions in the source game. The common cyclic
payment cancels. The mass and near-uniformity bounds control the change
in each of the at most two contributing terms.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open scoped BigOperators

def conditionedOne (n : Nat) (p : Nat → Rat) (i : Nat) : Rat :=
  p (movePosition n (.primary i true)) / groupMass n p i

theorem conditioned_factor (n : Nat) (p : Nat → Rat) {i : Nat}
    (inside : i < n) (positive : 0 < groupMass n p i) (bit : Bool) :
    groupMass n p i * (if bit then conditionedOne n p i else 1 - conditionedOne n p i) =
      p (movePosition n (.primary i bit)) := by
  have one : groupMass n p i * conditionedOne n p i = p (movePosition n (.primary i true)) := by
    rw [conditionedOne, mul_comm (groupMass n p i), div_mul_cancel₀ _ positive.ne']
  cases bit
  · simp only [Bool.false_eq_true, ite_false]
    rw [mul_sub, mul_one, one, groupMass, ite_eq_left inside]
    simp only [movePosition, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    ring
  · exact one

theorem conditionedOne_unit (x : RePolymatrix.Instance) (p : Nat → Nat → Rat) (ε : Rat)
    (mixed : (buildGame x.val).MixedProfile p) (supported : (buildGame x.val).WellSupported ε p)
    (small : ε < lowerMass (sideSize x.val) / 3)
    (player : Bool) {j : Nat} (inside : j < sideSize x.val) :
    InUnit (conditionedOne (sideSize x.val) (p player.toNat) j) := by
  let n := sideSize x.val
  have jIndex : j < indexCount n := by unfold indexCount; omega
  have positive := (lowerMass_pos n).trans_le (equilibrium_mass_bound x p ε mixed supported small player j jIndex)
  have low := action_nonnegative x.val p mixed player (primary_mem_moves inside false)
  have high := action_nonnegative x.val p mixed player (primary_mem_moves inside true)
  unfold conditionedOne
  refine ⟨div_nonneg high positive.le, (div_le_iff₀ positive).mpr ?_⟩
  rw [one_mul, groupMass, ite_eq_left inside]
  simp only [movePosition, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at low ⊢
  linarith

private theorem conditioned_contribution (n : Nat) (p : Nat → Rat) (m : Matrix₂) (a : Bool)
    {j : Nat} (inside : j < n) (positive : 0 < groupMass n p j) :
    primaryContribution n p m a j = groupMass n p j * m.expected a (conditionedOne n p j) := by
  unfold primaryContribution Matrix₂.expected
  rw [← conditioned_factor _ _ inside positive false, ← conditioned_factor _ _ inside positive true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

private theorem expected_bounds (m : Matrix₂) (a : Bool) (r : Rat) (unit : InUnit r)
    (values : ∀ b, ReBimatrix.SmallPayoff (m.entry a b)) :
    0 ≤ m.expected a r ∧ m.expected a r ≤ 2 := by
  have low := smallPayoff_bounds (values false)
  have high := smallPayoff_bounds (values true)
  have rest := sub_nonneg.mpr unit.2
  unfold Matrix₂.expected
  exact ⟨add_nonneg (mul_nonneg rest low.1) (mul_nonneg unit.1 high.1),
    by linarith [mul_le_mul_of_nonneg_left low.2 rest, mul_le_mul_of_nonneg_left high.2 unit.1]⟩

/-- The conditional strategies have no profitable pure deviation above
the source tolerance bound. The expected payoffs use only the primary
interactions and no longer include the mass of each opponent pair. -/
theorem conditioned_payoff_gap (x : RePolymatrix.Instance) (p : Nat → Nat → Rat) (ε : Rat)
    (mixed : (buildGame x.val).MixedProfile p) (supported : (buildGame x.val).WellSupported ε p)
    (small : ε < lowerMass (sideSize x.val) / 3)
    (nonnegative : 0 ≤ ε) (player : Bool) {i : Nat} (inside : i < sideSize x.val) (a b : Bool)
    (played : 0 < p player.toNat (movePosition (sideSize x.val) (.primary i a))) :
    let n := sideSize x.val
    let q := p (!player).toNat
    let gain := fun j =>
      (primaryMatrix x.val player i j).expected b (conditionedOne n q j) -
        (primaryMatrix x.val player i j).expected a (conditionedOne n q j)
    ((primaryNeighbors x.val player i).map gain).sum ≤ 24 * (indexCount n : Rat) * ε := by
  dsimp only
  let n := sideSize x.val
  let q := p (!player).toNat
  let mass := groupMass n q
  let indices := primaryNeighbors x.val player i
  let gain := fun j =>
    (primaryMatrix x.val player i j).expected b (conditionedOne n q j) -
      (primaryMatrix x.val player i j).expected a (conditionedOne n q j)
  have range (j : Nat) (hj : j ∈ indices) : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
  have massBound (j : Nat) (hj : j < n) : lowerMass n ≤ mass j :=
    equilibrium_mass_bound x p ε mixed supported small (!player) j (by unfold indexCount; omega)
  apply recovered_gain_le n indices gain mass (mass 0) ε nonnegative
    (primaryNeighbors_length x player i) (massBound 0 (by omega))
  · intro j hj
    exact equilibrium_primary_masses_close x p ε mixed supported small (!player) (range j hj) (by omega)
  · intro j hj
    have unit := conditionedOne_unit x p ε mixed supported small (!player) (range j hj)
    have ha := expected_bounds (primaryMatrix x.val player i j) a _ unit
      (primary_small x (side x.val player)[i]? (side x.val (!player))[j]? a)
    have hb := expected_bounds (primaryMatrix x.val player i j) b _ unit
      (primary_small x (side x.val player)[i]? (side x.val (!player))[j]? b)
    exact abs_le.mpr ⟨by dsimp [gain]; linarith, by dsimp [gain]; linarith⟩
  · have gap := actionPayoffAt_gap x.val p ε supported player
      (primary_mem_moves inside a) (primary_mem_moves inside b) played
    rw [actionPayoffAt_primary _ _ _ inside a, actionPayoffAt_primary _ _ _ inside b,
      add_sub_add_right_eq_sub] at gap
    let f := fun bit j => primaryContribution n q (primaryMatrix x.val player i j) bit j
    have difference (j : Nat) (hj : j ∈ indices) : f b j - f a j = mass j * gain j := by
      have pos := (lowerMass_pos n).trans_le (massBound j (range j hj))
      dsimp only [f, gain]
      rw [conditioned_contribution _ _ _ b (range j hj) pos, conditioned_contribution _ _ _ a (range j hj) pos,
        mul_sub]
    rw [primary_sum_restrict, primary_sum_restrict] at gap
    have distributed (l : List Nat) :
        (l.map (fun j => f b j - f a j)).sum = (l.map (f b)).sum - (l.map (f a)).sum := by
      induction l with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [← distributed indices] at gap
    rwa [List.map_congr_left (fun j hj => difference j hj)] at gap

end TFNP.RePolymatrixToReBimatrix
