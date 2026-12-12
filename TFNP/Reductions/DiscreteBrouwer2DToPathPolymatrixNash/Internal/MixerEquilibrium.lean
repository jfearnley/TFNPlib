import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ActionPairs
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateEquilibrium

/-! # Equal pair masses follow from the mixer payoffs in a joined game -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar Polymatrix
open scoped BigOperators

theorem expected_matrix (f : Nat → Nat → Rational) (a : Action) (prob : Action → Rat) :
    expected (matrix 20 20 f) a prob = ∑ b : Action, prob b * (f a b).toRat := by
  unfold expected matrix
  apply Finset.sum_congr rfl
  intro b _
  rw [table_entry _ _ _ _ _ (by simp) (by simp)]
  simp only [List.getElem_range]

theorem mixer_left (stake : Rational) (p : Action → Rat) (r : Register) (b : Fin 2) :
    expected (mixerInteraction stake).left (move (r, b)) p = stake.toRat * mass p r := by
  rw [mixerInteraction, expected_matrix, ← filter_register p r stake.toRat]
  simp only [register_move, beq_iff_eq]
  apply Finset.sum_congr rfl
  intro a _
  have eq : (r.val = register a.val) ↔ (register a.val = r.val) := eq_comm
  simp only [eq]
  split <;> simp

theorem mixer_right (stake : Rational) (p : Action → Rat) (r : Register) (b : Fin 2) :
    expected (mixerInteraction stake).right (move (r, b)) p = -stake.toRat * mass p r := by
  rw [mixerInteraction, expected_matrix, ← filter_register p r (-stake.toRat)]
  simp only [register_move, beq_iff_eq]
  apply Finset.sum_congr rfl
  intro a _
  have eq : (r.val = register a.val) ↔ (register a.val = r.val) := eq_comm
  simp only [eq]
  split <;> simp

/-- The mixer plays only maximally loaded pairs. Its opponent pays the
penalty for the chosen pair and receives ordinary payoffs from at most
two other interactions. -/
theorem mixer_forces_uniform (spineProb mixerProb : Action → Rat)
    (ordinary spineScore mixerScore : Action → Rat) (stake B : Rat)
    (spineTotal : ∑ a, spineProb a = 1) (mixerTotal : ∑ a, mixerProb a = 1)
    (ordinaryBound : ∀ a, -(2 * B) ≤ ordinary a ∧ ordinary a ≤ 2 * B)
    (stakePos : 0 < stake) (stakeLarge : 40 * B < stake)
    (spineValue : ∀ r b, spineScore (move (r, b)) = ordinary (move (r, b)) - stake * mass mixerProb r)
    (mixerValue : ∀ r b, mixerScore (move (r, b)) = stake * mass spineProb r)
    (spineOptimal : ∀ a a', 0 < spineProb a → spineScore a' ≤ spineScore a)
    (mixerOptimal : ∀ a a', 0 < mixerProb a → mixerScore a' ≤ mixerScore a)
    (r : Register) : mass spineProb r = 1 / 10 := by
  apply pairMass_eq (mixer := mass mixerProb) (stake := stake) (bound := B)
  · rwa [mass_sum]
  · rwa [mass_sum]
  · exact stakePos
  · exact stakeLarge
  · intro i j present
    obtain ⟨b, active⟩ := action_exists_of_mass_pos mixerProb i present
    have best := mixerOptimal (move (i, b)) (negativeMove j) active
    unfold negativeMove at best
    rw [mixerValue, mixerValue] at best
    exact le_of_mul_le_mul_left best stakePos
  · intro i j present
    obtain ⟨b, active⟩ := action_exists_of_mass_pos spineProb i present
    have best := spineOptimal (move (i, b)) (negativeMove j) active
    unfold negativeMove at best
    rw [spineValue, spineValue] at best
    have upper := (ordinaryBound (move (i, b))).2
    have lower := (ordinaryBound (negativeMove j)).1
    unfold negativeMove at lower
    linarith

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
