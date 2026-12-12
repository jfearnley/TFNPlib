import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PayoffBounds
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.AdjacentPayoffs

/-! # Each variable and constraint player assigns mass one tenth to each pair -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix
open scoped BigOperators

theorem mixerStake_toRat (p : Program) : (mixerStake p).toRat = 40 * (payoffsBound p : Rat) + 1 := by
  rw [mixerStake, Rational.toRat_eq_div]
  norm_num [Nat.cast_mul, Nat.cast_add]

theorem uniform (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (i : Nat) (pos : 0 < i) (inside : i ≤ (links p).length) (r : Register) :
    mass (spine profile i) r = 1 / 10 := by
  let data := links p
  change i ≤ data.length at inside
  have here : i < (join data).actions.length := by rw [join_playerCount]; omega
  have before : i-1 < (join data).actions.length := by rw [join_playerCount]; omega
  have hasPrev : i-1 < data.length := by omega
  have nextPrev : i-1+1 = i := by omega
  let prev := data[i-1]?.getD default
  let next := data[i]?.getD default
  let stake := (mixerStake p).toRat
  let bound : Rat := payoffsBound p
  let ordinary (a : Action) :=
    (if i < data.length then expected next.spine.left a (spine profile (i+1)) else 0) +
    expected prev.spine.right a (spine profile (i-1))
  have branch : prev.branch = mixerInteraction (mixerStake p) :=
    (links_entries p (i-1) hasPrev 0 0).1
  obtain ⟨_, mixed, _⟩ := (PathPolymatrixNash.isSolution_iff 400 (joinInstance data) profile).mp solution
  have prob := checkMixedProfile_sound (join data) profile mixed
  have prior := marginal_mass profile data prob (i-1) before
  have current := marginal_mass profile data prob i here
  have ordinaryBound (a : Action) : -(2 * bound) ≤ ordinary a ∧ ordinary a ≤ 2 * bound := by
    have prevBound : -bound ≤ expected prev.spine.right a (spine profile (i-1)) ∧
        expected prev.spine.right a (spine profile (i-1)) ≤ bound :=
      expected_bounded _ _ _ _ prior.1 prior.2.2.1
        (fun b => abs_le.mp (links_entries p (i-1) hasPrev a b).2.2)
    unfold ordinary
    split
    · rename_i hasNext
      have after : i+1 < (join data).actions.length := by rw [join_playerCount]; omega
      have nextProb := marginal_mass profile data prob (i+1) after
      have nextBound : -bound ≤ expected next.spine.left a (spine profile (i+1)) ∧
          expected next.spine.left a (spine profile (i+1)) ≤ bound :=
        expected_bounded _ _ _ _ nextProb.1 nextProb.2.2.1
          (fun b => abs_le.mp (links_entries p i hasNext a b).2.1)
      constructor <;> linarith [prevBound.1, prevBound.2, nextBound.1, nextBound.2]
    · have nonneg : 0 ≤ bound := by positivity
      constructor <;> linarith [prevBound.1, prevBound.2]
  have spineValue (j : Register) (bit : Fin 2) :
      spineScore data profile i (move (j, bit)) =
        ordinary (move (j, bit)) - stake * mass (leaf profile (i-1)) j := by
    rw [spineScore_adjacent data profile i _ inside, ite_eq_left pos]
    change _ + (expected prev.spine.right _ _ + expected prev.branch.right _ _) = _
    rw [branch, mixer_right]
    simp [ordinary, stake, next, sub_eq_add_neg, add_assoc]
  have mixerValue (j : Register) (bit : Fin 2) :
      leafScore data profile (i-1) (move (j, bit)) = stake * mass (spine profile i) j := by
    rw [leafScore_adjacent, ite_eq_left hasPrev, nextPrev]
    change expected prev.branch.left _ _ = _
    rw [branch, mixer_left]
  have stakePos : 0 < stake := by rw [show stake = (mixerStake p).toRat from rfl, mixerStake_toRat]; positivity
  have stakeLarge : 40 * bound < stake := by rw [show stake = (mixerStake p).toRat from rfl, mixerStake_toRat]; simp [bound]
  exact mixer_forces_uniform _ _ _ _ _ stake bound current.2.2.1 prior.2.2.2 ordinaryBound stakePos stakeLarge
    spineValue mixerValue (joined_bestResponses data profile solution i here).1
    (joined_bestResponses data profile solution (i-1) before).2 r

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
