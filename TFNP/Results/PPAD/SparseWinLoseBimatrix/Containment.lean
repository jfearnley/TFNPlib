import TFNP.Problems.SparseWinLoseBimatrix.Verifier
import TFNP.Reductions.SparseWinLoseBimatrixToBimatrixNash
import TFNP.Results.PPAD.BimatrixNash.Containment

/-! # Approximate 3-sparse win–lose bimatrix equilibrium is in PPAD via BimatrixNash -/

namespace TFNP

theorem sparseWinLoseBimatrix_inPPAD (accuracy : Nat → Rat)
    (nonnegative : ∀ n, 0 ≤ accuracy n) : InPPAD (sparseWinLoseBimatrix accuracy) :=
  GeneratedBy.of_reduction (bimatrixNash_inPPAD accuracy nonnegative)
    ⟨sparseWinLoseBimatrixToBimatrixNashReduction accuracy⟩

end TFNP
