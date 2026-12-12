import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GatePayoffs

/-! # Best-response comparisons enforce one arithmetic gate -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram
open scoped BigOperators

theorem variable_expected (rules : Register → GateRule) (onRight : Bool)
    (p : Action → Rat) (target : Register) (action : Fin 2) (slot : Register)
    (active : ∀ r, (rules r).forward = onRight ∧ (rules r).target = target.val ↔ r = slot) :
    (∑ c, p c * (variablePayoff (rules (move.symm c).1) onRight (move (target, action)) c).toRat) =
      p (move (slot, if action.val = 1 then 0 else 1)) := by
  rw [← move.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, variablePayoff, indicator_toRat, register_move, signal_move]
  have inner (r : Register) :
      (∑ b : Fin 2, p (move (r, b)) *
        (if (((rules r).forward == onRight) && (target.val == (rules r).target)) &&
          ((action.val == 1) != (b.val == 1)) then 1 else 0)) =
        if r = slot then p (move (slot, if action.val = 1 then 0 else 1)) else 0 := by
    rw [Fin.sum_univ_two]
    have rule : (((rules r).forward == onRight) && (target.val == (rules r).target)) = true ↔ r = slot := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      simpa only [eq_comm (a := (rules r).target)] using active r
    by_cases eq : r = slot
    · subst r
      have ok := rule.mpr rfl
      by_cases on : action.val = 1 <;> simp [ok, on]
    · have off : (((rules r).forward == onRight) && (target.val == (rules r).target)) = false :=
        Bool.eq_false_iff.mpr (fun h => eq (rule.mp h))
      simp [off, eq]
  simp_rw [inner]
  simp

/-- Once the matrix payoffs have been identified, the two supported action
comparisons are enough to recover the clipped affine gate equation. -/
theorem gate_eq_of_local_scores (value falseValue test falseTest input : Rat)
    (targetMass : value + falseValue = 1/10) (testMass : test + falseTest = 1/10)
    (targetNonnegative : 0 ≤ value ∧ 0 ≤ falseValue)
    (testNonnegative : 0 ≤ test ∧ 0 ≤ falseTest)
    (targetFirst : 0 < value → test ≤ falseTest)
    (targetSecond : 0 < falseValue → falseTest ≤ test)
    (testFirst : 0 < test → input ≤ value)
    (testSecond : 0 < falseTest → value ≤ input) :
    value = min (max input 0) (1/10) := by
  have tv : falseValue = 1/10 - value := by linarith
  have tt : falseTest = 1/10 - test := by linarith
  rw [tt] at targetFirst testSecond
  rw [tv, tt] at targetSecond
  exact gate_clamp targetNonnegative.1 (by linarith [targetNonnegative.2])
    testNonnegative.1 (by linarith [testNonnegative.2])
    targetFirst targetSecond testFirst testSecond

theorem scaled_clamp (v : Rat) :
    10 * min (max v 0) (1/10) = clip (10*v) := by
  unfold clip
  have hp : (0 : Rat) ≤ 10 := by decide
  rw [mul_min_of_nonneg _ _ hp, mul_max_of_nonneg _ _ hp]
  norm_num

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
