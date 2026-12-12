import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.VariableScores

/-! # A path equilibrium satisfies each forward gate and each return wire -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix

theorem valueAt_slot (prob : Action → Rat) (r : Register) : valueAt prob r.val = prob (positiveMove r) := by
  simp only [valueAt, dite_eq_left r.isLt, Fin.eta]

private theorem comparisons (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (j : Nat) (hj : j < p.length) (slot target : Register)
    (targetEq : (gateRuleAt p j hj slot).target = target.val)
    (score : ∀ b : Fin 2,
      spineScore (links p) profile (targetIndex j (gateRuleAt p j hj slot)) (move (target, b)) =
        spine profile (constraintIndex j) (move (slot, otherAction b)) +
          -(mixerStake p).toRat * mass (leaf profile (targetIndex j (gateRuleAt p j hj slot)-1)) target) :
    let rule := gateRuleAt p j hj slot
    let input := linearValue (spine profile (sourceIndex j rule)) rule.operation
    spine profile (targetIndex j rule) (positiveMove target) = min (max input 0) (1/10) := by
  let rule := gateRuleAt p j hj slot
  let ti := targetIndex j rule
  let ci := constraintIndex j
  let vp := spine profile ti
  let cp := spine profile ci
  let input := linearValue (spine profile (sourceIndex j rule)) rule.operation
  have ciInside : ci < (links p).length := constraintIndex_lt p hj
  have ciPos : 0 < ci := by simp [ci, constraintIndex]
  have tiInside : ti ≤ (links p).length := by
    unfold ti targetIndex
    split
    · exact variableIndex_le _ (Nat.succ_le_of_lt hj)
    · exact variableIndex_le _ hj.le
  have tiPos : 0 < ti := by simp [ti, targetIndex, variableIndex]
  have ciLegal : ci < (join (links p)).actions.length := by rw [join_playerCount]; omega
  have tiLegal : ti < (join (links p)).actions.length := by rw [join_playerCount]; omega
  obtain ⟨_, checked, _⟩ := (PathPolymatrixNash.isSolution_iff 400 (joinInstance (links p)) profile).mp solution
  have mixed := checkMixedProfile_sound _ _ checked
  have cm := marginal_mass profile (links p) mixed ci ciLegal
  have vm := marginal_mass profile (links p) mixed ti tiLegal
  have cb := (joined_bestResponses _ profile solution ci ciLegal).1
  have vb := (joined_bestResponses _ profile solution ti tiLegal).1
  have cMass := uniform p profile solution ci ciPos ciInside.le slot
  have vMass := uniform p profile solution ti tiPos tiInside target
  have scoreV := score
  have scoreC (b : Fin 2) :
      spineScore (links p) profile ci (move (slot,b)) =
        (if b.val = 1 then vp (positiveMove target) else input) +
          -(mixerStake p).toRat * mass (leaf profile (variableIndex j)) slot := by
    have h := constraint_score p profile mixed j hj slot b
    change _ = (if b.val = 1 then valueAt vp rule.target else input) + _ at h
    rw [show rule.target = target.val from targetEq, valueAt_slot] at h
    exact h
  change vp (positiveMove target) = min (max input 0) (1/10)
  apply gate_eq_of_local_scores (falseValue := vp (negativeMove target)) (test := cp (positiveMove slot))
    (falseTest := cp (negativeMove slot))
  · unfold mass at vMass
    linarith
  · unfold mass at cMass
    linarith
  · exact ⟨vm.1 _, vm.1 _⟩
  · exact ⟨cm.1 _, cm.1 _⟩
  · intro active
    have compare := vb (positiveMove target) (negativeMove target) active
    change spineScore (links p) profile ti (move (target,0)) ≤
      spineScore (links p) profile ti (move (target,1)) at compare
    rw [scoreV 0, scoreV 1] at compare
    change cp (positiveMove slot) + _ ≤ cp (negativeMove slot) + _ at compare
    linarith
  · intro active
    have compare := vb (negativeMove target) (positiveMove target) active
    change spineScore (links p) profile ti (move (target,1)) ≤
      spineScore (links p) profile ti (move (target,0)) at compare
    rw [scoreV 0, scoreV 1] at compare
    change cp (negativeMove slot) + _ ≤ cp (positiveMove slot) + _ at compare
    linarith
  · intro active
    have compare := cb (positiveMove slot) (negativeMove slot) active
    change spineScore (links p) profile ci (move (slot,0)) ≤
      spineScore (links p) profile ci (move (slot,1)) at compare
    rw [scoreC 0, scoreC 1] at compare
    change input + _ ≤ vp (positiveMove target) + _ at compare
    linarith
  · intro active
    have compare := cb (negativeMove slot) (positiveMove slot) active
    change spineScore (links p) profile ci (move (slot,1)) ≤
      spineScore (links p) profile ci (move (slot,0)) at compare
    rw [scoreC 0, scoreC 1] at compare
    change vp (positiveMove target) + _ ≤ input + _ at compare
    linarith

theorem forward_gate (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (j : Nat) (hj : j < p.length) (r : Register) (small : r.val < 8) :
    valueAt (spine profile (variableIndex (j+1))) r.val =
      min (max (linearValue (spine profile (variableIndex j)) (p[j].gateAt r.val)) 0) (1/10) := by
  have rule : gateRuleAt p j hj r = ⟨true, r.val, p[j].gateAt r.val⟩ := by
    simp [gateRuleAt, gateRule, small]
  rw [valueAt_slot]
  have coord (b : Fin 2) := variable_forward_score p profile j hj r small b
  have score := comparisons p profile solution j hj r r (by rw [rule])
  simp only [rule, sourceIndex, targetIndex, ↓reduceIte] at score
  have prevIx : variableIndex (j+1) - 1 = constraintIndex j := by
    simp [variableIndex, constraintIndex, Nat.mul_add, Nat.add_assoc]
  exact score (fun b => by simpa only [prevIx] using coord b)

theorem backward_gate (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (j : Nat) (hj : j < p.length) (r : Register) (large : 8 ≤ r.val) :
    let target := backTarget (j == 0) r
    let source := if j+1 == p.length then r.val-8 else r.val
    valueAt (spine profile (variableIndex j)) target.val =
      min (max (valueAt (spine profile (variableIndex (j+1))) source) 0) (1/10) := by
  let t := backTarget (j == 0) r
  let s := if j+1 == p.length then r.val-8 else r.val
  have rule : gateRuleAt p j hj r = ⟨false, t.val, .copy s⟩ := by
    have outside : ¬r.val < 8 := Nat.not_lt_of_ge large
    simp only [gateRuleAt, gateRule, outside, ↓reduceIte, t, s, backTarget]
    split <;> rfl
  change valueAt (spine profile (variableIndex j)) t.val =
    min (max (valueAt (spine profile (variableIndex (j+1))) s) 0) (1/10)
  rw [valueAt_slot]
  have score := comparisons p profile solution j hj r t (by rw [rule])
  simp only [rule, sourceIndex, targetIndex, Bool.false_eq_true, ↓reduceIte, linearValue] at score
  exact score (variable_backward_score p profile j hj r large)

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
