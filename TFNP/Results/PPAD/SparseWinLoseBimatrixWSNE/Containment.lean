import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier
import TFNP.Reductions.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix
import TFNP.Results.PPAD.SparseWinLoseBimatrix.Containment

/-! # Well-supported equilibrium in 3-sparse win–lose games is in PPAD -/

namespace TFNP

open SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix (nashAccuracy)

theorem sparseWinLoseBimatrixWSNE_inPPAD (accuracy : Nat → Rat)
    (positive : ∀ n, 0 < accuracy n) : InPPAD (sparseWinLoseBimatrixWSNE accuracy) :=
  GeneratedBy.of_reduction
    (sparseWinLoseBimatrix_inPPAD (nashAccuracy accuracy) (by
      intro n
      unfold nashAccuracy
      positivity))
    ⟨sparseWinLoseBimatrixWSNEToSparseWinLoseBimatrixReduction accuracy positive⟩

end TFNP
