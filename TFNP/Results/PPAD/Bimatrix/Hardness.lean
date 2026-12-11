import TFNP.Problems.Bimatrix.Verifier
import TFNP.Reductions.ReBimatrixToBimatrix
import TFNP.Results.PPAD.ReBimatrix.Hardness

/-!
# PPAD-hardness of exact rational bimatrix equilibrium

Reduce from the restricted {0,1,2,8} game at zero tolerance.
-/

namespace TFNP

theorem bimatrix_ppadHard : PPADHard bimatrix := by
  let accuracy := RePolymatrixToReBimatrix.bimatrixAccuracy Rational.zero.toRat
  have nonnegative (n : Nat) : 0 ≤ accuracy n := by
    simp [accuracy, RePolymatrixToReBimatrix.bimatrixAccuracy]
  obtain ⟨r⟩ := reBimatrix_ppadHard Rational.zero (by norm_num)
  exact ⟨(reBimatrixToBimatrixReduction accuracy nonnegative).comp r⟩

end TFNP
