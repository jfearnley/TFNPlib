import TFNP.Problems.BimatrixNash
import TFNP.Problems.PolymatrixWSNE

/-!
# Exact Nash equilibrium in a rational bimatrix game

An instance is two nonempty action sets with arbitrary rational payoff
matrices. The answer is a rational mixed profile within the coordinate
budget of the fixed-point construction. The verifier checks that every
played action is a best response, the exact Nash condition.

## References

Chen, Deng and Teng, §2.1 of
[Settling the Complexity of Computing Two-Player Nash Equilibria](https://arxiv.org/abs/0704.1678),
define the bimatrix equilibrium problem.
-/

namespace TFNP.Bimatrix

open Polymatrix PTime.Encoding

def WellFormed (g : Game) : Prop := g.valid = true ∧ BimatrixNash.IsBimatrix g

abbrev Instance := {g : Game // WellFormed g}
abbrev Answer := Profile

def IsSolution (g : Instance) (p : Answer) : Prop :=
  PolymatrixWSNE.check Rational.zero g.val p = true

def problem : Problem := PolymatrixWSNE.problemFor WellFormed Rational.zero

theorem isSolution_iff (g : Instance) (p : Answer) :
    IsSolution g p ↔ PolymatrixWSNE.checkBudget g.val p = true ∧
      checkMixedProfile g.val p = true ∧ g.val.WellSupported 0 p.toRat := by
  have den := ((Rational.valid_iff _).mp (Rational.normalize_valid Rational.zero)).1
  unfold IsSolution PolymatrixWSNE.check PolymatrixWSNE.checkCanonical
  rw [Bool.and_eq_true, checkSupportedProfile_iff _ _ _ g.property.1 den]
  simp only [Rational.normalize_toRat, Rational.toRat_zero]

/-- Every accepted exact profile also fits the approximate Nash budget. -/
theorem probabilityProfileSize_le (g : Instance) (p : Answer) (accepted : IsSolution g p) :
    probabilityProfileSize p ≤ BimatrixNash.witnessLimit g.val := by
  obtain ⟨budget, mixed, _⟩ := (isSolution_iff g p).mp accepted
  have size := PolymatrixWSNE.probabilityProfileSize_le_of_budget g.val p budget mixed
  rw [BimatrixNash.witnessLimit_eq]
  exact size.trans (Nat.mul_le_mul_right _
    (by decide : profileCutoffCoefficient + 8 ≤ 2 * profileCutoffCoefficient))

end TFNP.Bimatrix
