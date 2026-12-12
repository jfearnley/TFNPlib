import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier
import TFNP.Reductions.BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE
import TFNP.Results.PPAD.BimatrixStageThreeReady.Hardness

/-! # PPAD-hardness of well-supported equilibrium in 3-sparse win–lose games -/

namespace TFNP

open TypeTwoColumnSimulation (winLoseAccuracy)

theorem sparseWinLoseBimatrixWSNE_ppadHard : PPADHard (sparseWinLoseBimatrixWSNE winLoseAccuracy) := by
  obtain ⟨hard⟩ := bimatrixStageThreeReady_ppadHard
  exact ⟨bimatrixStageThreeReadyToSparseWinLoseBimatrixWSNEReduction.comp hard⟩

end TFNP
