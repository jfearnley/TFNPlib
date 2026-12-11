import TFNP.Reductions.BimatrixNashToBimatrix
import TFNP.Reductions.ReBimatrixToStageOne.Maps
import TFNP.Reductions.TypeOneColumnSimulation.StageOneRecoveryCertificate

/-!
# Restricted bimatrix reduces to covered stage-one bimatrix equilibrium

Use one level-eight simulation per player. Recover by reversing the
simulations and rounding the final mixed profile. Both maps are
certified on the search problems' encodings.

## References

Batziou, Fearnley, Ghosh and Savani, Section 6.1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS1).
-/

namespace TFNP.ReBimatrixToStageOne

open PTime.Encoding PTime.TM Polymatrix TypeOneColumnSimulation

private theorem sourceGame_certified :
    Certified (ReBimatrix.problem sourceAccuracy).encoding Game.binaryEncoding
      (fun x => x.val.game) :=
  ⟨retypeCertificate BimatrixNashToBimatrix.gameData_tm_certificate Subtype.val _
    (fun _ => rfl) (fun _ => rfl)⟩

private theorem map_certified :
    Certified (ReBimatrix.problem sourceAccuracy).encoding
      (BimatrixStageOne.problem stageOneAccuracy).encoding targetInstance := by
  obtain ⟨buildGame⟩ := stageOneGame_certified
  obtain ⟨project⟩ := sourceGame_certified
  exact ⟨retypeCertificate ((stageOneData_tm_certificate.comp buildGame).comp project)
    id targetInstance (fun _ => rfl) (fun _ => rfl)⟩

set_option maxHeartbeats 1500000 in
private theorem recover_certified :
    Certified (pairEncoding (ReBimatrix.problem sourceAccuracy).encoding
      (BimatrixStageOne.problem stageOneAccuracy).answerEncoding)
      (ReBimatrix.problem sourceAccuracy).answerEncoding recover := by
  obtain ⟨raw⟩ := stageOneRecovery_certified
  obtain ⟨project⟩ := sourceGame_certified
  let input := (ReBimatrix.problem sourceAccuracy).encoding
  let output := (BimatrixStageOne.problem stageOneAccuracy).answerEncoding
  exact ⟨raw.comp (PairCertificate.pair (project.comp (PairCertificate.first input output))
    (PairCertificate.second input output))⟩

end TFNP.ReBimatrixToStageOne

namespace TFNP

open ReBimatrixToStageOne TypeOneColumnSimulation in
def reBimatrixToStageOneReduction :
    Reduction (ReBimatrix.problem sourceAccuracy) (BimatrixStageOne.problem stageOneAccuracy) where
  map := targetInstance
  recover := recover
  map_certified := map_certified
  recover_certified := recover_certified
  correct := recover_correct

end TFNP
