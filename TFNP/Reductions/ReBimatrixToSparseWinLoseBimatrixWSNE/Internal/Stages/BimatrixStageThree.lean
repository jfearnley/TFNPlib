import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageTwo

/-!
# Well-supported equilibrium in stage-three bimatrix games

The dual simulations leave at most one two in each row and column of
both owner-first payoff matrices. The two action counts can differ.
The covered variant requires each opposing action to admit a response
of payoff at least one. Tolerance uses the larger action count.

## References

Batziou, Fearnley, Ghosh and Savani, Definition 6.3 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThree

open Polymatrix BimatrixNash
open BimatrixStageOne (two ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount)

def RowShape (row : List Rational) : Prop :=
  ((∀ q ∈ row, ZeroOrOne q) ∧ nonzeroCount row ≤ 3) ∨
    ((∀ q ∈ row, SmallPayoff q) ∧ row.countP (· == two) = 1 ∧ nonzeroCount row ≤ 2)

def CoveredMatrix (rows columns : Nat) (m : PayoffMatrix) : Prop :=
  (∀ i < rows, RowShape ((List.range columns).map (m.entry i))) ∧
    (∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => m.entry i j)) ∧
    (∀ j < columns, ∃ i < rows, 1 ≤ (m.entry i j).toRat)

def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧
    ∀ e ∈ x.game.edges,
      CoveredMatrix (x.game.actionCount 0) (x.game.actionCount 1) e.leftPayoff ∧
        CoveredMatrix (x.game.actionCount 1) (x.game.actionCount 0) e.rightPayoff

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

def problem (accuracy : Nat → Rat) : Problem :=
  BimatrixWSNE.problemFor (WellFormed accuracy)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThree
