import TFNP.Problems.SparseWinLoseBimatrix.Verifier
import TFNP.Reductions.SparseWinLoseBimatrixToPolymatrixWSNE
import TFNP.Results.PPAD.PolymatrixWSNE.Containment

/-! # Approximate equilibrium in 3-sparse win–lose bimatrix games is in PPAD -/

namespace TFNP

theorem sparseWinLoseBimatrix_inPPAD (accuracy : Nat → Rat)
    (nonnegative : ∀ n, 0 ≤ accuracy n) : InPPAD (sparseWinLoseBimatrix accuracy) :=
  (polymatrixWSNE_inPPAD Rational.zero (by simp)).elim fun r =>
    ⟨r.comp (sparseWinLoseBimatrixToPolymatrixWSNEReduction accuracy nonnegative)⟩

end TFNP
