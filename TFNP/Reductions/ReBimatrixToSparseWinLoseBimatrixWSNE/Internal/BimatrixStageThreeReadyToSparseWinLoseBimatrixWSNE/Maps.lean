import TFNP.Problems.SparseWinLoseBimatrixWSNE
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.BoundedRecovery

/-! # Typed instance and recovery maps for the sparse win–lose reduction -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE

open Polymatrix TypeTwoColumnSimulation
open DualColumnSimulation (maxActions stageThreeAccuracy stageThreeTolerance_value)

abbrev Source := BimatrixStageThree.readyProblem stageThreeAccuracy
abbrev Target := SparseWinLoseBimatrixWSNE.problem winLoseAccuracy

private theorem target_wellFormed (x : Source.Instance) :
    SparseWinLoseBimatrix.WellFormed winLoseAccuracy (winLoseData (winLoseGame x.val.game)) := by
  obtain ⟨rows, columns, a, b, eq, rowPos, colPos, va, vb, ha, hb, ra, rb⟩ := ready_components x
  rw [eq]
  obtain ⟨nm, mk, valid, bimatrix, shape⟩ := winLoseGame_shape rows columns a b rowPos colPos va vb ha hb ra rb
  have positive : 0 < maxActions (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game) :=
    rowPos.trans_le (le_max_left ..)
  have targetPos := positive.trans_le (nm.trans mk)
  exact ⟨⟨valid, bimatrix, winLoseTolerance_valid targetPos, (winLoseAccuracy_of_pos targetPos).symm⟩, shape⟩

def targetInstance (x : Source.Instance) : Target.Instance :=
  ⟨winLoseData (winLoseGame x.val.game), target_wellFormed x⟩

def recover (input : Source.Instance × Target.Answer) : Source.Answer :=
  let g := input.1.val.game
  let ε := winLoseTolerance (maxActions (winLoseGame g))
  recoverWinLoseBounded ε g input.2

theorem recover_correct (x : Source.Instance) (p : Target.Answer)
    (accepted : Target.IsSolution (targetInstance x) p) :
    Source.IsSolution x (recover (x, p)) := by
  obtain ⟨rows, columns, a, b, eq, rowPos, colPos, va, vb, ha, hb, ra, rb⟩ := ready_components x
  have checked : BimatrixWSNE.check (targetInstance x).val p = true := accepted
  have profile := (Bool.and_eq_true_iff.mp checked).2
  change checkSupportedProfile (winLoseTolerance (maxActions (winLoseGame x.val.game)))
    (winLoseGame x.val.game) p = true at profile
  rw [eq] at profile
  have toleranceEq := x.property.1.1.2.2.2
  have actionCount : x.val.actionCount = max rows.length columns.length := by
    unfold BimatrixNash.Data.actionCount
    rw [eq]
    rfl
  have bound : 1 / ((winLoseCoefficient : Rat) * ((max rows.length columns.length : Nat) : Rat)^13) ≤
      x.val.tolerance.toRat := by
    rw [toleranceEq, actionCount]
    simpa only [winLoseCoefficient, stageThreeAccuracy, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (stageThreeTolerance_value (max rows.length columns.length)).symm.le
  have den := ((Rational.valid_iff _).mp x.property.1.1.2.2.1).1
  have result := recoverWinLoseBounded_checked rowPos colPos va vb ha hb ra rb x.val.tolerance den bound p profile
  change BimatrixWSNE.check ⟨x.val.game, x.val.tolerance⟩ (recover (x, p)) = true
  unfold recover
  rw [eq]
  exact result

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE
