import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Marginalization in the caterpillar-to-path reduction

A path player may correlate the two components of its action. Every old
payoff against that player depends on only one marginal. A deviation in
either old action is realized by changing that component of a supported
joint action.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open scoped BigOperators

section
variable {A B : Type} [Fintype A] [Fintype B]

def firstMarginal (p : A × B → Rat) (a : A) : Rat := ∑ b : B, p (a, b)

def secondMarginal (p : A × B → Rat) (b : B) : Rat := ∑ a : A, p (a, b)

theorem firstMarginal_sum (p : A × B → Rat) :
    ∑ a, firstMarginal p a = ∑ c, p c := by
  simp only [firstMarginal, Fintype.sum_prod_type]

theorem secondMarginal_sum (p : A × B → Rat) :
    ∑ b, secondMarginal p b = ∑ c, p c := by
  simp only [secondMarginal, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype A] in
theorem firstMarginal_positive (p : A × B → Rat) (a : A) (h : 0 < firstMarginal p a) :
    ∃ b, 0 < p (a, b) := by
  by_contra! allNonpositive
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => allNonpositive b))) h

omit [Fintype B] in
theorem secondMarginal_positive (p : A × B → Rat) (b : B) (h : 0 < secondMarginal p b) :
    ∃ a, 0 < p (a, b) := by
  by_contra! allNonpositive
  exact (not_lt_of_ge (Finset.sum_nonpos (fun a _ => allNonpositive a))) h

theorem sum_jointPayoff (p : A × B → Rat) (u : A → Rat) (v : B → Rat) :
    ∑ c, p c * (u c.1 + v c.2) =
      (∑ a, firstMarginal p a * u a) + ∑ b, secondMarginal p b * v b := by
  rw [Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib, firstMarginal, secondMarginal, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))]

theorem marginalBestResponses (p : A × B → Rat) (u : A → Rat) (v : B → Rat)
    (best : ∀ c d : A × B, 0 < p c → u d.1 + v d.2 ≤ u c.1 + v c.2) :
    (∀ a a', 0 < firstMarginal p a → u a' ≤ u a) ∧
      (∀ b b', 0 < secondMarginal p b → v b' ≤ v b) := by
  constructor
  · intro a a' active
    obtain ⟨b, hb⟩ := firstMarginal_positive p a active
    exact le_of_add_le_add_right (best (a, b) (a', b) hb)
  · intro b b' active
    obtain ⟨a, ha⟩ := secondMarginal_positive p b active
    exact le_of_add_le_add_left (best (a, b) (a, b') ha)

end

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
