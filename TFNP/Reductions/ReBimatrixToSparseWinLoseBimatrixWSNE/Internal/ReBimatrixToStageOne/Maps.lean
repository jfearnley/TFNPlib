import TFNP.Reductions.RePolymatrixToReBimatrix.Construction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneArithmetic

/-! # Typed instance and answer maps for stage one -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.ReBimatrixToStageOne

open Polymatrix TypeOneColumnSimulation

def coefficient : Rational := ⟨1, 4⟩

abbrev sourceAccuracy : Nat → Rat := RePolymatrixToReBimatrix.bimatrixAccuracy coefficient.toRat

private theorem sourceLayout (x : ReBimatrix.Instance sourceAccuracy) :
    ∃ (rows columns : List Unit) (a b : PayoffMatrix),
      x.val.game = ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ ∧
        rows.length = columns.length ∧ 0 < columns.length ∧
        a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true ∧
        ReBimatrix.MatrixShape columns.length a ∧ ReBimatrix.MatrixShape columns.length b := by
  obtain ⟨⟨⟨actions, edges⟩, inputTolerance⟩, wellFormed⟩ := x
  obtain ⟨valid, two, e, edgesEq, leftEq, rightEq⟩ := And.intro wellFormed.1.1 wellFormed.1.2.1
  change actions.length = 2 at two
  change edges = [e] at edgesEq
  obtain ⟨rows, columns, rfl⟩ := List.length_eq_two.mp two
  subst edges
  obtain ⟨left, right, a, b⟩ := e
  change left = 0 at leftEq
  change right = 1 at rightEq
  subst left
  subst right
  have data : 0 < rows.length ∧ 0 < columns.length ∧
      a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true := by
    simpa [Game.valid, Edge.valid, Game.actionCount, and_assoc] using valid
  have size : rows.length = columns.length := wellFormed.2.1
  have shapes := wellFormed.2.2 ⟨0, 1, a, b⟩ (by simp)
  have count : (⟨⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, inputTolerance⟩ : BimatrixNash.Data).actionCount =
      columns.length := by
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  rw [count] at shapes
  exact ⟨rows, columns, a, b, rfl, size, data.2.1, data.2.2.1, data.2.2.2, shapes.1, shapes.2⟩

private theorem target_wellFormed (x : ReBimatrix.Instance sourceAccuracy) :
    BimatrixStageOne.WellFormed stageOneAccuracy (stageOneData (stageOneGame x.val.game)) := by
  let g := stageOneGame x.val.game
  let δ := stageOneTolerance (g.actionCount 0)
  obtain ⟨rows, columns, a, b, eq, size, positive, _, _, _, _⟩ := sourceLayout x
  have growth := stageOneGame_size rows columns a b size
  have positiveTarget : 0 < g.actionCount 0 := by
    dsimp only [g]
    rw [eq]
    exact positive.trans_le growth.1
  have square : g.actionCount 0 = g.actionCount 1 := by
    dsimp only [g]
    rw [eq]
    exact growth.2.2
  have accuracy : δ.toRat = stageOneAccuracy ((⟨g, δ⟩ : BimatrixNash.Data).actionCount) := by
    change (stageOneTolerance (g.actionCount 0)).toRat =
      (stageOneTolerance (max (g.actionCount 0) (g.actionCount 1))).toRat
    rw [← square, max_self]
  exact stageOneGame_wellFormed x stageOneAccuracy δ (stageOneTolerance_valid positiveTarget) accuracy

def targetInstance (x : ReBimatrix.Instance sourceAccuracy) :
    BimatrixStageOne.Instance stageOneAccuracy :=
  ⟨stageOneData (stageOneGame x.val.game), target_wellFormed x⟩

def recover (input : ReBimatrix.Instance sourceAccuracy × BimatrixStageOne.Answer) : ReBimatrix.Answer :=
  let g := input.1.val.game
  let ε := stageOneTolerance ((stageOneGame g).actionCount 0)
  recoverStageOneBounded ε g input.2

theorem recover_correct (x : ReBimatrix.Instance sourceAccuracy) (p : BimatrixStageOne.Answer)
    (accepted : (BimatrixStageOne.problem stageOneAccuracy).IsSolution (targetInstance x) p) :
    (ReBimatrix.problem sourceAccuracy).IsSolution x (recover (x, p)) := by
  obtain ⟨rows, columns, a, b, eq, size, positive, validA, validB, shapeA, shapeB⟩ := sourceLayout x
  have checked : BimatrixWSNE.check (targetInstance x).val p = true := accepted
  have profile := (Bool.and_eq_true_iff.mp checked).2
  change checkSupportedProfile (stageOneTolerance ((stageOneGame x.val.game).actionCount 0))
      (stageOneGame x.val.game) p = true at profile
  rw [eq] at profile
  have toleranceEq := x.property.1.2.2.2
  have actionCount : x.val.actionCount = columns.length := by
    unfold BimatrixNash.Data.actionCount
    rw [eq]
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  have δ : 1 / (96 * (columns.length : Rat)) ≤ x.val.tolerance.toRat := by
    rw [toleranceEq, actionCount]
    unfold sourceAccuracy RePolymatrixToReBimatrix.bimatrixAccuracy
    have quarter : coefficient.toRat = 1 / 4 := by norm_num [coefficient, Rational.toRat_eq_div]
    rw [quarter]
    have n : (columns.length : Rat) ≠ 0 := by exact_mod_cast positive.ne'
    exact le_of_eq (by field_simp; norm_num)
  have den := ((Rational.valid_iff _).mp x.property.1.2.2.1).1
  have result := recoverStageOneBounded_checked size positive validA validB shapeA shapeB
    x.val.tolerance den δ p profile
  change BimatrixWSNE.check ⟨x.val.game, x.val.tolerance⟩ (recover (x, p)) = true
  unfold recover
  rw [eq]
  exact result

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.ReBimatrixToStageOne
