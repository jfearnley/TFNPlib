import TFNP.Problems.BimatrixStageOne.Verifier
import TFNP.Reductions.ReBimatrixToStageOne
import TFNP.Results.PPAD.ReBimatrix.Hardness

/-! # PPAD-hardness of covered stage-one bimatrix equilibrium -/

namespace TFNP

theorem bimatrixStageOne_ppadHard :
    PPADHard (bimatrixStageOne TypeOneColumnSimulation.stageOneAccuracy) := by
  have threshold : ReBimatrixToStageOne.coefficient.toRat < 1 / 2 := by
    norm_num [ReBimatrixToStageOne.coefficient, Rational.toRat_eq_div]
  obtain ⟨hard⟩ := reBimatrix_ppadHard ReBimatrixToStageOne.coefficient threshold
  exact ⟨reBimatrixToStageOneReduction.comp hard⟩

end TFNP
