import TFNP.Problems.BimatrixStageThree.Verifier
import TFNP.Reductions.BimatrixStageTwoToStageThree
import TFNP.Results.PPAD.BimatrixStageTwo.Hardness

/-! # PPAD-hardness of covered stage-three bimatrix equilibrium -/

namespace TFNP

theorem bimatrixStageThree_ppadHard :
    PPADHard (bimatrixStageThree DualColumnSimulation.stageThreeAccuracy) := by
  obtain ⟨hard⟩ := bimatrixStageTwo_ppadHard
  exact ⟨bimatrixStageTwoToStageThreeReduction.comp hard⟩

end TFNP
