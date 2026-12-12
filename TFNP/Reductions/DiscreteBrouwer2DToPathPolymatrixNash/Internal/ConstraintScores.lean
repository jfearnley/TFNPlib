import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.LayerMixing
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.LayerLinks

/-! # Identify the expected payoffs of a constraint player's two actions -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix
open scoped BigOperators

def gateRuleAt (p : Program) (j : Nat) (hj : j < p.length) (r : Register) : GateRule :=
  gateRule p[j] (j == 0) (j+1 == p.length) r.val

def sourceIndex (j : Nat) (rule : GateRule) : Nat :=
  variableIndex (if rule.forward then j else j+1)

def targetIndex (j : Nat) (rule : GateRule) : Nat :=
  variableIndex (if rule.forward then j+1 else j)

private theorem constraint_score_sum (step : Step) (first last : Bool) (r : Register) (b : Fin 2)
    (left right : Action → Rat) (leftTotal : ∑ a, left a = 1) (rightTotal : ∑ a, right a = 1) :
    let rule := gateRule step first last r.val
    let source := if rule.forward then left else right
    let target := if rule.forward then right else left
    expected (constraintToVariable step first last).left (move (r, b)) right +
      expected (variableToConstraint step first last).right (move (r, b)) left =
      if b.val = 1 then valueAt target rule.target else linearValue source rule.operation := by
  let rule := gateRule step first last r.val
  unfold constraintToVariable variableToConstraint
  simp only [expected_matrix, register_move]
  change (∑ a : Action, right a * (constraintPayoff rule true (move (r, b)) a).toRat) +
    (∑ a : Action, left a * (constraintPayoff rule false (move (r, b)) a).toRat) = _
  cases forward : rule.forward
  · simpa only [forward, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using
      constraint_scores rule r right left rightTotal b
  · rw [add_comm]
    simpa only [forward, Bool.not_true, ↓reduceIte] using constraint_scores rule r left right leftTotal b

theorem constraint_score (p : Program) (profile : Profile)
    (mixed : (join (links p)).MixedProfile profile.toRat) (j : Nat) (hj : j < p.length)
    (r : Register) (b : Fin 2) :
    let rule := gateRuleAt p j hj r
    let source := spine profile (sourceIndex j rule)
    let target := spine profile (targetIndex j rule)
    spineScore (links p) profile (constraintIndex j) (move (r, b)) =
      (if b.val = 1 then valueAt target rule.target else linearValue source rule.operation) +
        -(mixerStake p).toRat * mass (leaf profile (variableIndex j)) r := by
  have constraintInside := constraintIndex_lt p hj
  have leftIn : variableIndex j < (join (links p)).actions.length := by
    rw [join_playerCount]
    have le := variableIndex_le p hj.le
    omega
  have rightIn : variableIndex (j+1) < (join (links p)).actions.length := by
    rw [join_playerCount]
    have le : variableIndex (j+1) ≤ (links p).length := variableIndex_le p (Nat.succ_le_of_lt hj)
    omega
  have earlier : constraintIndex j - 1 = variableIndex j := by simp [constraintIndex, variableIndex]
  have later : constraintIndex j + 1 = variableIndex (j+1) := by
    unfold constraintIndex variableIndex
    omega
  have pos : 0 < constraintIndex j := by simp [constraintIndex]
  rw [spineScore_adjacent _ _ _ _ constraintInside.le, ite_eq_left constraintInside, ite_eq_left pos,
    earlier, later, variable_link _ _ hj, constraint_link _ _ hj]
  simp only [Option.getD_some]
  rw [mixer_right, ← add_assoc]
  have leftTotal := (marginal_mass profile (links p) mixed _ leftIn).2.2.1
  have rightTotal := (marginal_mass profile (links p) mixed _ rightIn).2.2.1
  rw [constraint_score_sum _ _ _ _ _ _ _ leftTotal rightTotal]
  cases h : (gateRule p[j] (j == 0) (j+1 == p.length) r.val).forward <;>
    simp [gateRuleAt, sourceIndex, targetIndex, h]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
