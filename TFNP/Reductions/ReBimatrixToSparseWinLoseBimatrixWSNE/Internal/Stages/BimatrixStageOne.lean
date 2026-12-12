import TFNP.Problems.ReBimatrix

/-!
# Well-supported equilibrium in stage-one bimatrix games

Both players' matrices have the shapes in Definition 6.1 and every
column has a nonzero payoff. The construction preserves this coverage,
which the next simulation uses for its best-response payoff bound. The
matrices use owner-first storage as in `ReBimatrix`.

## References

Batziou, Fearnley, Ghosh and Savani, Definition 6.1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOne

open Polymatrix BimatrixNash
open ReBimatrix (SmallPayoff nonzeroCount)

def two : Rational := ⟨2, 1⟩

def four : Rational := ⟨4, 1⟩

def ZeroOrOne (q : Rational) : Prop := q = Rational.zero ∨ q = Rational.one

def RowShape (row : List Rational) : Prop :=
  ((∀ q ∈ row, ZeroOrOne q) ∧ nonzeroCount row ≤ 3) ∨
    ((∀ q ∈ row, SmallPayoff q) ∧ row.countP (· == two) = 1 ∧ nonzeroCount row ≤ 2) ∨
      ((∀ q ∈ row, q = Rational.zero ∨ q = four) ∧ nonzeroCount row = 2)

def ColumnShape (col : List Rational) : Prop :=
  ((∀ q ∈ col, SmallPayoff q) ∧ col.countP (· == two) ≤ 1 ∧ nonzeroCount col ≤ 3) ∨
    ((∀ q ∈ col, ZeroOrOne q ∨ q = four) ∧ col.countP (· == four) = 1 ∧ nonzeroCount col ≤ 4)

def MatrixShape (n : Nat) (m : PayoffMatrix) : Prop :=
  (∀ a < n, RowShape ((List.range n).map (m.entry a))) ∧
    ∀ b < n, ColumnShape ((List.range n).map fun a => m.entry a b)

/-- Every opposing action has a response with payoff at least one. -/
def ColumnCovered (n : Nat) (m : PayoffMatrix) : Prop :=
  ∀ j < n, ∃ i < n, 1 ≤ (m.entry i j).toRat

def CoveredMatrix (n : Nat) (m : PayoffMatrix) : Prop :=
  MatrixShape n m ∧ ColumnCovered n m

def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧ x.game.actionCount 0 = x.game.actionCount 1 ∧
    ∀ e ∈ x.game.edges, CoveredMatrix x.actionCount e.leftPayoff ∧ CoveredMatrix x.actionCount e.rightPayoff

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

def problem (accuracy : Nat → Rat) : Problem :=
  BimatrixWSNE.problemFor (WellFormed accuracy)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOne
