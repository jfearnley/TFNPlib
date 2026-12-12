import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoPassive
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassShape

/-!
# The two level-four passes

Apply the level-four simulation to each player. The already simulated
matrix keeps its stage-two shape through the other player's pass.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageTwoGame (g : Game) : Game :=
  simulatePlayer .four true (simulatePlayer .four false g)

theorem stageTwoGame_size (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) :
    let g := stageTwoGame ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    columns.length ≤ g.actionCount 0 ∧ g.actionCount 0 ≤ 9 * columns.length ∧
      g.actionCount 0 = g.actionCount 1 :=
  twoPass_size .four rows columns a b size

/-- Unpack a covered stage-one instance in owner-first storage. -/
theorem stageOne_components {sourceAccuracy : Nat → Rat} (x : BimatrixStageOne.Instance sourceAccuracy) :
    ∃ (rows columns : List Unit) (a b : PayoffMatrix),
      x.val.game = ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ ∧
        rows.length = columns.length ∧ 0 < rows.length ∧ 0 < columns.length ∧
        a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true ∧
        BimatrixStageOne.CoveredMatrix columns.length a ∧ BimatrixStageOne.CoveredMatrix columns.length b := by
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
  exact ⟨rows, columns, a, b, rfl, size, data.1, data.2.1, data.2.2.1, data.2.2.2, shapes.1, shapes.2⟩

/-- Assigning the target tolerance to the two-pass output gives a legal covered stage-two instance. -/
theorem stageTwoGame_wellFormed {sourceAccuracy : Nat → Rat}
    (x : BimatrixStageOne.Instance sourceAccuracy) (accuracy : Nat → Rat) (δ : Rational) (δValid : δ.valid = true)
    (δEq : δ.toRat = accuracy ((⟨stageTwoGame x.val.game, δ⟩ : BimatrixNash.Data).actionCount)) :
    BimatrixStageTwo.WellFormed accuracy ⟨stageTwoGame x.val.game, δ⟩ := by
  obtain ⟨rows, columns, a, b, eq, size, rowPos, _, validA, validB, shapeA, shapeB⟩ := stageOne_components x
  rw [eq] at δEq ⊢
  obtain ⟨valid, bimatrix, equal, shape⟩ := twoPass_shape .four
    BimatrixStageOne.CoveredMatrix BimatrixStageTwo.CoveredMatrix active_stageTwo
    (passive_stageOne .four) (passive_stageTwo .four) rows columns a b size rowPos validA validB shapeA shapeB
  exact ⟨⟨valid, bimatrix, δValid, δEq⟩, equal, shape⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
