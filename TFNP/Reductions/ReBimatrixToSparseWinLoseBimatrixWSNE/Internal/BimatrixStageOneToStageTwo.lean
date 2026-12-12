import TFNP.Reductions.BimatrixCertificates
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOneToStageTwo.Maps
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoCertificate

/-!
# Covered stage-one bimatrix games reduce to covered stage-two games

Simulate both players at level four and use a smaller target tolerance.
Recovery reverses the passes and rounds the result at the source
tolerance and bit budget.

## References

Batziou, Fearnley, Ghosh and Savani, §6.1 and Lemma 7 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS1).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal

open BimatrixStageOneToStageTwo TypeOneColumnSimulation in
def bimatrixStageOneToStageTwoReduction :
    Reduction (BimatrixStageOne.problem stageOneAccuracy) (BimatrixStageTwo.problem stageTwoAccuracy) where
  map := targetInstance
  recover := recover
  map_certified := BimatrixCertificates.mapCertified stageTwoGame_certified
    ⟨stageTwoData_tm_certificate⟩ (fun _ => rfl)
  recover_certified := BimatrixCertificates.recoverCertified stageTwoRecovery_certified (fun _ => rfl)
  correct := recover_correct

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal
