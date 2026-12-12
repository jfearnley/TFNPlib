import TFNP.Reductions.BimatrixStageOneToStageThreeReady
import TFNP.Results.PPAD.BimatrixStageOne.Hardness

/-! # PPAD-hardness of type-two-ready stage-three bimatrix equilibrium -/

namespace TFNP

theorem bimatrixStageThreeReady_ppadHard :
    PPADHard (bimatrixStageThreeReady DualColumnSimulation.stageThreeAccuracy) := by
  obtain ⟨hard⟩ := bimatrixStageOne_ppadHard
  exact ⟨bimatrixStageOneToStageThreeReadyReduction.comp hard⟩

end TFNP
