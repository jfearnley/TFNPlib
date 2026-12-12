import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoRecoveryCertificate

/-! # Typed maps and correctness for the stage-two reduction -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOneToStageTwo

open Polymatrix TypeOneColumnSimulation

private theorem target_wellFormed (x : BimatrixStageOne.Instance stageOneAccuracy) :
    BimatrixStageTwo.WellFormed stageTwoAccuracy (stageTwoData (stageTwoGame x.val.game)) := by
  let g := stageTwoGame x.val.game
  let δ := stageTwoTolerance (g.actionCount 0)
  obtain ⟨rows, columns, a, b, eq, size, _, positive, _, _, _, _⟩ := stageOne_components x
  have growth := stageTwoGame_size rows columns a b size
  have positiveTarget : 0 < g.actionCount 0 := by
    dsimp only [g]
    rw [eq]
    exact positive.trans_le growth.1
  have square : g.actionCount 0 = g.actionCount 1 := by
    dsimp only [g]
    rw [eq]
    exact growth.2.2
  have accuracy : δ.toRat = stageTwoAccuracy ((⟨g, δ⟩ : BimatrixNash.Data).actionCount) := by
    change (stageTwoTolerance (g.actionCount 0)).toRat =
      (stageTwoTolerance (max (g.actionCount 0) (g.actionCount 1))).toRat
    rw [← square, max_self]
  exact stageTwoGame_wellFormed x stageTwoAccuracy δ
    (twoPassTolerance_valid (by decide : (0 : Nat) < 192 * 17088^2) positiveTarget) accuracy

def targetInstance (x : BimatrixStageOne.Instance stageOneAccuracy) :
    BimatrixStageTwo.Instance stageTwoAccuracy :=
  ⟨stageTwoData (stageTwoGame x.val.game), target_wellFormed x⟩

def recover (input : BimatrixStageOne.Instance stageOneAccuracy × BimatrixStageTwo.Answer) :
    BimatrixStageOne.Answer :=
  let g := input.1.val.game
  let ε := stageTwoTolerance ((stageTwoGame g).actionCount 0)
  recoverStageTwoBounded ε g input.2

theorem recover_correct (x : BimatrixStageOne.Instance stageOneAccuracy) (p : BimatrixStageTwo.Answer)
    (accepted : (BimatrixStageTwo.problem stageTwoAccuracy).IsSolution (targetInstance x) p) :
    (BimatrixStageOne.problem stageOneAccuracy).IsSolution x (recover (x, p)) := by
  obtain ⟨rows, columns, a, b, eq, size, _, positive, validA, validB, shapeA, shapeB⟩ := stageOne_components x
  have checked : BimatrixWSNE.check (targetInstance x).val p = true := accepted
  have profile := (Bool.and_eq_true_iff.mp checked).2
  change checkSupportedProfile (stageTwoTolerance ((stageTwoGame x.val.game).actionCount 0))
      (stageTwoGame x.val.game) p = true at profile
  rw [eq] at profile
  have toleranceEq := x.property.1.2.2.2
  have actionCount : x.val.actionCount = columns.length := by
    unfold BimatrixNash.Data.actionCount
    rw [eq]
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  have δ : 1 / (192 * 17088^2 * (columns.length : Rat)^5) ≤ x.val.tolerance.toRat := by
    rw [toleranceEq, actionCount]
    exact (stageOneTolerance_value columns.length).symm.le
  have den := ((Rational.valid_iff _).mp x.property.1.2.2.1).1
  have result := recoverStageTwoBounded_checked size positive validA validB shapeA shapeB
    x.val.tolerance den δ p profile
  change BimatrixWSNE.check ⟨x.val.game, x.val.tolerance⟩ (recover (x, p)) = true
  unfold recover
  rw [eq]
  exact result

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOneToStageTwo
