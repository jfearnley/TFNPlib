import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassShape

/-!
# The two level-eight passes

Simulate the row player and then the column player. The matrix of the
second player retains its restricted shape through the first pass. The
first player's new stage-one shape and coverage survive the second pass.
The tolerance is assigned by the reduction using the target action count.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageOneGame (g : Game) : Game :=
  simulatePlayer .eight true (simulatePlayer .eight false g)

theorem stageOneGame_size (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) :
    let g := stageOneGame ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    columns.length ≤ g.actionCount 0 ∧ g.actionCount 0 ≤ 9 * columns.length ∧
      g.actionCount 0 = g.actionCount 1 :=
  twoPass_size .eight rows columns a b size

/-- Assigning any valid rational representation of the target tolerance
to the two-pass output gives a legal stage-one instance. -/
theorem stageOneGame_wellFormed {sourceAccuracy : Nat → Rat}
    (x : ReBimatrix.Instance sourceAccuracy) (accuracy : Nat → Rat) (δ : Rational) (δValid : δ.valid = true)
    (δEq : δ.toRat = accuracy ((⟨stageOneGame x.val.game, δ⟩ : BimatrixNash.Data).actionCount)) :
    BimatrixStageOne.WellFormed accuracy ⟨stageOneGame x.val.game, δ⟩ := by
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
  obtain ⟨valid, bimatrix, equal, shape⟩ := twoPass_shape .eight
    ReBimatrix.MatrixShape BimatrixStageOne.CoveredMatrix active_stageOne
    (passive_reBimatrix .eight) (passive_stageOne .eight) rows columns a b size data.1
    data.2.2.1 data.2.2.2 shapes.1 shapes.2
  exact ⟨⟨valid, bimatrix, δValid, δEq⟩, equal, shape⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
