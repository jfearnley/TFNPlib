import TFNP.Reductions.BimatrixCertificates
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwoToStageThree.Maps
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeCertificate

/-!
# Covered stage-two bimatrix games reduce to covered stage-three games

Apply the dual column simulation to each player. Recovery reverses
both passes and rounds the returned equilibrium at the source tolerance.

## References

Batziou, Fearnley, Ghosh and Savani, §6.2 and Theorem 4 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal

open BimatrixStageTwoToStageThree DualColumnSimulation in
open TypeOneColumnSimulation (stageTwoAccuracy) in
def bimatrixStageTwoToStageThreeReduction :
    Reduction (BimatrixStageTwo.problem stageTwoAccuracy) (BimatrixStageThree.problem stageThreeAccuracy) where
  map := targetInstance
  recover := recover
  map_certified := BimatrixCertificates.mapCertified stageThreeGame_certified
    ⟨stageThreeData_tm_certificate⟩ (fun _ => rfl)
  recover_certified := BimatrixCertificates.recoverCertified stageThreeRecovery_certified (fun _ => rfl)
  correct := recover_correct

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal
