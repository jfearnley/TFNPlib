import TFNP.Reductions.BimatrixCertificates
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.ReBimatrixToStageOne.Maps
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneRecoveryCertificate

/-!
# Restricted bimatrix reduces to covered stage-one bimatrix equilibrium

Use one level-eight simulation per player. Recover by reversing the
simulations and rounding the final mixed profile. Both maps are
certified on the search problems' encodings.

## References

Batziou, Fearnley, Ghosh and Savani, Section 6.1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS1).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal

open ReBimatrixToStageOne TypeOneColumnSimulation in
def reBimatrixToStageOneReduction :
    Reduction (ReBimatrix.problem sourceAccuracy) (BimatrixStageOne.problem stageOneAccuracy) where
  map := targetInstance
  recover := recover
  map_certified := BimatrixCertificates.mapCertified stageOneGame_certified
    ⟨stageOneData_tm_certificate⟩ (fun _ => rfl)
  recover_certified := BimatrixCertificates.recoverCertified stageOneRecovery_certified (fun _ => rfl)
  correct := recover_correct

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal
