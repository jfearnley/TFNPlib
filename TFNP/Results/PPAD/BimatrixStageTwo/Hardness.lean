import TFNP.Problems.BimatrixStageTwo.Verifier
import TFNP.Reductions.BimatrixStageOneToStageTwo
import TFNP.Results.PPAD.BimatrixStageOne.Hardness

/-! # PPAD-hardness of covered stage-two bimatrix equilibrium -/

namespace TFNP

theorem bimatrixStageTwo_ppadHard :
    PPADHard (bimatrixStageTwo TypeOneColumnSimulation.stageTwoAccuracy) := by
  obtain ⟨hard⟩ := bimatrixStageOne_ppadHard
  exact ⟨bimatrixStageOneToStageTwoReduction.comp hard⟩

end TFNP
