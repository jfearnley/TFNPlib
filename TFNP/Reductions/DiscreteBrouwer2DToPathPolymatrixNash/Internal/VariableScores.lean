import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ConstraintScores
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.LocalGate

/-! # Each variable register compares against just one constraint pair -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix
open scoped BigOperators

def otherAction (b : Fin 2) : Fin 2 := if b.val = 1 then 0 else 1

private theorem variable_matrix (step : Step) (first last onRight : Bool) (r : Register) (b : Fin 2)
    (q : Action → Rat) :
    expected (matrix 20 20 (fun a c => variablePayoff (gateRule step first last (register c)) onRight a c))
      (move (r, b)) q =
      ∑ c, q c * (variablePayoff (gateRule step first last (move.symm c).1.val) onRight (move (r, b)) c).toRat := by
  rw [expected_matrix]
  rfl

private theorem matrix_expected_active (step : Step) (first last onRight : Bool) (r : Register) (b : Fin 2)
    (q : Action → Rat) (slot : Register)
    (active : ∀ i : Register,
      (gateRule step first last i.val).forward = onRight ∧
        (gateRule step first last i.val).target = r.val ↔ i = slot) :
    expected (matrix 20 20 (fun a c => variablePayoff (gateRule step first last (register c)) onRight a c))
      (move (r, b)) q = q (move (slot, otherAction b)) := by
  rw [variable_matrix]
  exact variable_expected (fun i => gateRule step first last i.val) onRight q r b slot active

private theorem matrix_expected_inactive (step : Step) (first last onRight : Bool) (r : Register) (b : Fin 2)
    (q : Action → Rat)
    (inactive : ∀ i : Register,
      ¬ ((gateRule step first last i.val).forward = onRight ∧
        (gateRule step first last i.val).target = r.val)) :
    expected (matrix 20 20 (fun a c => variablePayoff (gateRule step first last (register c)) onRight a c))
      (move (r, b)) q = 0 := by
  rw [variable_matrix]
  have term (c : Action) :
      (variablePayoff (gateRule step first last (move.symm c).1.val) onRight (move (r,b)) c).toRat = 0 := by
    simp only [variablePayoff, register_move, indicator_toRat, Bool.and_eq_true, beq_iff_eq]
    split
    · rename_i on
      exact (inactive (move.symm c).1 ⟨on.1.1, on.1.2.symm⟩).elim
    · rfl
  simp [term]

private theorem active_forward (step : Step) (first last : Bool) (r : Register) (small : r.val < 8)
    (i : Register) :
    (gateRule step first last i.val).forward = true ∧ (gateRule step first last i.val).target = r.val ↔ i = r := by
  by_cases inside : i.val < 8
  · simpa [gateRule, inside] using (show i.val = r.val ↔ i = r from ⟨Fin.ext, congrArg Fin.val⟩)
  · have neq : i ≠ r := by rintro rfl; contradiction
    simp [gateRule, inside, neq]

private theorem inactive_forward (step : Step) (first last : Bool) (r : Register) (large : 8 ≤ r.val)
    (i : Register) :
    ¬ ((gateRule step first last i.val).forward = true ∧ (gateRule step first last i.val).target = r.val) := by
  by_cases inside : i.val < 8
  · have neq : i.val ≠ r.val := by omega
    simp [gateRule, inside, neq]
  · simp [gateRule, inside]

private theorem inactive_backward (step : Step) (last : Bool) (r : Register) (small : r.val < 8)
    (i : Register) :
    ¬ ((gateRule step false last i.val).forward = false ∧ (gateRule step false last i.val).target = r.val) := by
  by_cases inside : i.val < 8
  · simp [gateRule, inside]
  · have neq : i.val ≠ r.val := by omega
    simp [gateRule, inside, neq]

def backTarget (first : Bool) (r : Register) : Register :=
  if first then ⟨r.val - 8, by omega⟩ else r

private theorem active_backward (step : Step) (first last : Bool) (r : Register) (large : 8 ≤ r.val)
    (i : Register) :
    (gateRule step first last i.val).forward = false ∧
      (gateRule step first last i.val).target = (backTarget first r).val ↔ i = r := by
  by_cases inside : i.val < 8
  · have neq : i ≠ r := by rintro rfl; omega
    simp [gateRule, inside, neq]
  cases first
  · simpa [gateRule, inside, backTarget] using (show i.val = r.val ↔ i = r from ⟨Fin.ext, congrArg Fin.val⟩)
  · have same : i.val - 8 = r.val - 8 ↔ i = r := by
      constructor
      · intro eq
        apply Fin.ext
        omega
      · rintro rfl
        rfl
    simpa [gateRule, inside, backTarget] using same

attribute [local irreducible] spineScore expected matrix

set_option maxHeartbeats 1600000 in
theorem variable_forward_score (p : Program) (profile : Profile) (j : Nat) (hj : j < p.length)
    (r : Register) (small : r.val < 8) (b : Fin 2) :
    spineScore (links p) profile (variableIndex (j+1)) (move (r,b)) =
      spine profile (constraintIndex j) (move (r, otherAction b)) +
        -(mixerStake p).toRat * mass (leaf profile (constraintIndex j)) r := by
  have here := variableIndex_le p (show j+1 ≤ p.length from Nat.succ_le_of_lt hj)
  have pos : 0 < variableIndex (j+1) := by simp [variableIndex]
  have prevIx : variableIndex (j+1) - 1 = constraintIndex j := by
    simp [variableIndex, constraintIndex, Nat.mul_add, Nat.add_assoc]
  have inputPay :
      expected ((links p)[constraintIndex j]?.getD default).spine.right
        (move (r,b)) (spine profile (constraintIndex j)) =
      spine profile (constraintIndex j) (move (r, otherAction b)) := by
    rw [constraint_link p j hj, Option.getD_some]
    exact matrix_expected_active p[j] (j == 0) (j+1 == p.length) true r b
      (spine profile (constraintIndex j)) r (active_forward _ _ _ r small)
  have future :
      (if variableIndex (j+1) < (links p).length then
        expected ((links p)[variableIndex (j+1)]?.getD default).spine.left
          (move (r,b)) (spine profile (variableIndex (j+1)+1))
      else 0) = 0 := by
    by_cases after : j+1 < p.length
    · have nextIn : variableIndex (j+1) < (links p).length := by simp only [variableIndex, links_length]; omega
      have nextIx : variableIndex (j+1)+1 = constraintIndex (j+1) := by simp [variableIndex, constraintIndex]
      have first : (j+1 == 0) = false := by simp
      rw [ite_eq_left nextIn, nextIx, variable_link p (j+1) after, Option.getD_some, first]
      exact matrix_expected_inactive p[j+1] false ((j+1)+1 == p.length) false r b
        (spine profile (constraintIndex (j+1))) (inactive_backward _ _ r small)
    · have noNext : ¬variableIndex (j+1) < (links p).length := by
        simp only [variableIndex, links_length]
        omega
      rw [ite_eq_right noNext]
  have branch : ((links p)[constraintIndex j]?.getD default).branch = mixerInteraction (mixerStake p) := by
    rw [constraint_link p j hj, Option.getD_some]
  rw [spineScore_adjacent _ _ _ _ here, future, ite_eq_left pos, prevIx, inputPay, branch, mixer_right, zero_add]

set_option maxHeartbeats 1600000 in
theorem variable_backward_score (p : Program) (profile : Profile) (j : Nat) (hj : j < p.length)
    (r : Register) (large : 8 ≤ r.val) (b : Fin 2) :
    let target := backTarget (j == 0) r
    spineScore (links p) profile (variableIndex j) (move (target,b)) =
      spine profile (constraintIndex j) (move (r, otherAction b)) +
        -(mixerStake p).toRat * mass (leaf profile (variableIndex j - 1)) target := by
  let target := backTarget (j == 0) r
  change spineScore (links p) profile (variableIndex j) (move (target,b)) =
    spine profile (constraintIndex j) (move (r, otherAction b)) +
      -(mixerStake p).toRat * mass (leaf profile (variableIndex j - 1)) target
  have pos : 0 < variableIndex j := by simp [variableIndex]
  have here : variableIndex j < (links p).length := by simp only [variableIndex, links_length]; omega
  have prev : variableIndex j - 1 < (links p).length := by omega
  have afterIx : variableIndex j + 1 = constraintIndex j := by simp [variableIndex, constraintIndex]
  have branch := (links_entries p _ prev 0 0).1
  have outputPay :
      expected ((links p)[variableIndex j]?.getD default).spine.left
        (move (target,b)) (spine profile (constraintIndex j)) =
      spine profile (constraintIndex j) (move (r, otherAction b)) := by
    rw [variable_link p j hj, Option.getD_some]
    exact matrix_expected_active p[j] (j == 0) (j+1 == p.length) false target b
      (spine profile (constraintIndex j)) r (active_backward _ _ _ r large)
  have past :
      expected ((links p)[variableIndex j - 1]?.getD default).spine.right
        (move (target,b)) (spine profile (variableIndex j-1)) = 0 := by
    by_cases first : j = 0
    · subst j
      change expected idleInteraction.right (move (target,b)) (spine profile 0) = 0
      simp [expected, idleInteraction, PayoffMatrix.entry]
    · have prior : j-1 < p.length := by omega
      have beforeIx : variableIndex j - 1 = constraintIndex (j-1) := by
        unfold variableIndex constraintIndex
        omega
      have targetEq : target = r := by simp [target, backTarget, first]
      rw [beforeIx, constraint_link p (j-1) prior, Option.getD_some, targetEq]
      exact matrix_expected_inactive p[j-1] (j-1 == 0) ((j-1)+1 == p.length) true r b
        (spine profile (constraintIndex (j-1))) (inactive_forward _ _ _ r large)
  rw [spineScore_adjacent _ _ _ _ here.le, ite_eq_left here, ite_eq_left pos, afterIx,
    outputPay, past, branch, mixer_right, zero_add]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
