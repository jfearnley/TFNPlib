import TFNP.Reductions.BimatrixCertificates
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE.Maps
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.WinLoseCertificate

/-!
# Type-two-ready games reduce to 3-sparse win–lose games

Apply the type-two column simulation once for each player. Recover an
accepted source answer by reversing both simulations and rounding the
result to a rational grid within the source witness budget.

## References

Batziou, Fearnley, Ghosh and Savani, §6.3 and Appendix E of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS3).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal

open BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE TypeTwoColumnSimulation in
def bimatrixStageThreeReadyToSparseWinLoseBimatrixWSNEReduction : Reduction Source Target where
  map := targetInstance
  recover := recover
  map_certified := BimatrixCertificates.mapCertified winLoseGame_certified
    ⟨winLoseData_tm_certificate⟩ (fun _ => rfl)
  recover_certified := BimatrixCertificates.recoverCertified winLoseRecovery_certified (fun _ => rfl)
  correct := recover_correct

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal
