import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE
import TFNP.Results.PPAD.ReBimatrix.Hardness

/-! # PPAD-hardness of well-supported equilibrium in 3-sparse win–lose games -/

namespace TFNP

open ReBimatrixToSparseWinLoseBimatrixWSNE (sourceCoefficient sourceCoefficient_lt_half winLoseAccuracy)

theorem sparseWinLoseBimatrixWSNE_ppadHard : PPADHard (sparseWinLoseBimatrixWSNE winLoseAccuracy) := by
  obtain ⟨hard⟩ := reBimatrix_ppadHard sourceCoefficient sourceCoefficient_lt_half
  exact ⟨reBimatrixToSparseWinLoseBimatrixWSNEReduction.comp hard⟩

end TFNP
