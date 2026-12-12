import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeBoundedRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoRecovery

/-! # Typed maps and correctness for the stage-three reduction -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwoToStageThree

open Polymatrix DualColumnSimulation
open TypeOneColumnSimulation (stageTwoAccuracy stageTwoTolerance)

private theorem target_wellFormed (x : BimatrixStageTwo.Instance stageTwoAccuracy) :
    BimatrixStageThree.WellFormed stageThreeAccuracy (stageThreeData (stageThreeGame x.val.game)) := by
  obtain ⟨rows, columns, a, b, eq, _, rowPos, colPos, va, vb, ha, hb⟩ := stageTwo_components x
  rw [eq]
  obtain ⟨nm, mk, valid, bimatrix, shape⟩ := stageThreeGame_shape rows columns a b rowPos colPos va vb ha hb
  have positive : 0 < maxActions (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game) := rowPos.trans_le (le_max_left ..)
  exact ⟨⟨valid, bimatrix, stageThreeTolerance_valid (positive.trans_le (nm.trans mk)), rfl⟩, shape⟩

def targetInstance (x : BimatrixStageTwo.Instance stageTwoAccuracy) :
    BimatrixStageThree.Instance stageThreeAccuracy :=
  ⟨stageThreeData (stageThreeGame x.val.game), target_wellFormed x⟩

def recover (input : BimatrixStageTwo.Instance stageTwoAccuracy × BimatrixStageThree.Answer) :
    BimatrixStageTwo.Answer :=
  let g := input.1.val.game
  let ε := stageThreeTolerance (maxActions (stageThreeGame g))
  recoverStageThreeBounded ε g input.2

private theorem sourceTolerance_value (n : Nat) :
    (stageTwoTolerance n).toRat = 1 / ((stageThreeCoefficient : Rat) * (n : Rat)^9) := by
  rw [Rational.toRat_eq_div]
  change (1 : Rat) / ((2 * (192 * 17088^2) * 17088^2 * n^9 : Nat) : Rat) = _
  simp only [stageThreeCoefficient, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  ring

theorem recover_correct (x : BimatrixStageTwo.Instance stageTwoAccuracy) (p : BimatrixStageThree.Answer)
    (accepted : (BimatrixStageThree.problem stageThreeAccuracy).IsSolution (targetInstance x) p) :
    (BimatrixStageTwo.problem stageTwoAccuracy).IsSolution x (recover (x, p)) := by
  obtain ⟨rows, columns, a, b, eq, size, _, positive, validA, validB, ha, hb⟩ := stageTwo_components x
  have checked : BimatrixWSNE.check (targetInstance x).val p = true := accepted
  have profile := (Bool.and_eq_true_iff.mp checked).2
  change checkSupportedProfile (stageThreeTolerance (maxActions (stageThreeGame x.val.game)))
    (stageThreeGame x.val.game) p = true at profile
  rw [eq] at profile
  have toleranceEq := x.property.1.2.2.2
  have actionCount : x.val.actionCount = columns.length := by
    unfold BimatrixNash.Data.actionCount
    rw [eq]
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  have δ : 1 / ((stageThreeCoefficient : Rat) * (columns.length : Rat)^9) ≤ x.val.tolerance.toRat := by
    rw [toleranceEq, actionCount]
    exact (sourceTolerance_value columns.length).symm.le
  have den := ((Rational.valid_iff _).mp x.property.1.2.2.1).1
  have result := recoverStageThreeBounded_checked size positive validA validB ha hb x.val.tolerance den δ p profile
  change BimatrixWSNE.check ⟨x.val.game, x.val.tolerance⟩ (recover (x, p)) = true
  unfold recover
  rw [eq]
  exact result

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwoToStageThree
