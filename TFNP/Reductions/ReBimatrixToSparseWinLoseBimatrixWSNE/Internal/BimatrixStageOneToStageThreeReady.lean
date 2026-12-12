import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOneToStageTwo
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwoToStageThree
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ReadyColumns
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoReadyColumns

/-!
# The level-four and dual passes produce type-two-ready stage-three games

Use the existing certified maps and the stronger column invariants of
their outputs to refine the target of the composed reduction.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal

open PTime.TM
open TypeOneColumnSimulation (stageOneAccuracy stageTwoGame_ready)
open DualColumnSimulation (stageThreeAccuracy stageThreeGame_ready)

private def stageOneToStageThree :
    Reduction (BimatrixStageOne.problem stageOneAccuracy) (BimatrixStageThree.problem stageThreeAccuracy) :=
  bimatrixStageTwoToStageThreeReduction.comp bimatrixStageOneToStageTwoReduction

private theorem constructed_isReady (x : BimatrixStageOne.Instance stageOneAccuracy) :
    BimatrixStageThree.TypeTwoReady (stageOneToStageThree.map x).val :=
  stageThreeGame_ready (bimatrixStageOneToStageTwoReduction.map x) (stageTwoGame_ready x)

private def readyMap (x : BimatrixStageOne.Instance stageOneAccuracy) :
    (BimatrixStageThree.readyProblem stageThreeAccuracy).Instance :=
  ⟨(stageOneToStageThree.map x).val, (stageOneToStageThree.map x).property, constructed_isReady x⟩

def bimatrixStageOneToStageThreeReadyReduction :
    Reduction (BimatrixStageOne.problem stageOneAccuracy) (BimatrixStageThree.readyProblem stageThreeAccuracy) where
  map := readyMap
  recover := stageOneToStageThree.recover
  map_certified := by
    obtain ⟨machine⟩ := stageOneToStageThree.map_certified
    exact ⟨retypeCertificate machine id readyMap (fun _ => rfl) (fun _ => rfl)⟩
  recover_certified := stageOneToStageThree.recover_certified
  correct := stageOneToStageThree.correct

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal
