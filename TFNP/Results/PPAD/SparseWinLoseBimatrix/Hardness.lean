import TFNP.Problems.SparseWinLoseBimatrix.Verifier
import TFNP.Results.PPAD.SparseWinLoseBimatrixWSNE.Hardness
import TFNP.Reductions.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

/-! # PPAD-hardness of approximate Nash equilibrium in 3-sparse win–lose games -/

namespace TFNP

open ReBimatrixToSparseWinLoseBimatrixWSNE (winLoseAccuracy winLoseAccuracy_pos)
open SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix (nashAccuracy)

theorem sparseWinLoseBimatrix_ppadHard : PPADHard (sparseWinLoseBimatrix (nashAccuracy winLoseAccuracy)) := by
  obtain ⟨hard⟩ := sparseWinLoseBimatrixWSNE_ppadHard
  exact ⟨(sparseWinLoseBimatrixWSNEToSparseWinLoseBimatrixReduction winLoseAccuracy winLoseAccuracy_pos).comp hard⟩

end TFNP
