import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

/-! # Indices of variables, constraints, and their adjacent interactions -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram

def variableIndex (j : Nat) : Nat := 2*j+1

def constraintIndex (j : Nat) : Nat := 2*j+2

theorem variableIndex_le (p : Program) {j : Nat} (hi : j ≤ p.length) :
    variableIndex j ≤ (links p).length := by
  simp only [variableIndex, links_length]
  omega

theorem constraintIndex_lt (p : Program) {j : Nat} (hi : j < p.length) :
    constraintIndex j < (links p).length := by
  simp only [constraintIndex, links_length]
  omega

private theorem linksFrom_get (mixer : Interaction) (first : Bool) (p : Program)
    (i : Nat) (hi : i < p.length) :
    (linksFrom mixer first p)[2*i]? =
      some ⟨variableToConstraint p[i] (first && (i == 0)) (i+1 == p.length), mixer⟩ ∧
    (linksFrom mixer first p)[2*i+1]? =
      some ⟨constraintToVariable p[i] (first && (i == 0)) (i+1 == p.length), mixer⟩ := by
  induction p generalizing first i with
  | nil => simp at hi
  | cons step rest ih =>
    cases i with
    | zero =>
      have last : rest.isEmpty = (1 == (step :: rest).length) := by
        cases rest <;> rfl
      simp only [linksFrom, stepLinks, List.cons_append, List.nil_append, Nat.mul_zero, Nat.zero_add,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
        beq_self_eq_true, Bool.and_true, last, and_self]
    | succ i =>
      have inside : i < rest.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      obtain ⟨left, right⟩ := ih false i inside
      have even : 2 * (i + 1) = (2*i+1)+1 := by omega
      have edge : (i+1+1 == (step :: rest).length) = (i+1 == rest.length) := by
        simp
      have notFirst : (i + 1 == 0) = false := by simp
      simp only [linksFrom, stepLinks, List.cons_append, List.nil_append, even,
        List.getElem?_cons_succ, List.getElem_cons_succ, edge, notFirst, Bool.and_false,
        Bool.false_and, left, right, and_self]

theorem variable_link (p : Program) (j : Nat) (hj : j < p.length) :
    (links p)[variableIndex j]? =
      some ⟨variableToConstraint p[j] (j == 0) (j+1 == p.length), mixerInteraction (mixerStake p)⟩ := by
  simp only [links, variableIndex, List.getElem?_cons_succ]
  simpa only [Bool.true_and] using (linksFrom_get _ true p j hj).1

theorem constraint_link (p : Program) (j : Nat) (hj : j < p.length) :
    (links p)[constraintIndex j]? =
      some ⟨constraintToVariable p[j] (j == 0) (j+1 == p.length), mixerInteraction (mixerStake p)⟩ := by
  rw [show constraintIndex j = (2*j+1)+1 by simp [constraintIndex, Nat.add_assoc]]
  simp only [links, List.getElem?_cons_succ]
  simpa only [Bool.true_and] using (linksFrom_get _ true p j hj).2

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
