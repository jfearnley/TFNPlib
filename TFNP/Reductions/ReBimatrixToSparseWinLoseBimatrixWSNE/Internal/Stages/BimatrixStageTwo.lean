import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageOne

/-!
# Well-supported equilibrium in stage-two bimatrix games

Payoff shapes follow Definition 6.2. The covered variant keeps a
positive payoff in each column. For a row with two twos, the unique
unit payoffs in their columns are also required to occupy distinct
rows. The level-four simulation provides this property, and the dual
simulation uses it when encoding the two columns together.

## References

Batziou, Fearnley, Ghosh and Savani, Definition 6.2, Lemma 7, and §6.2
of [The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwo

open Polymatrix BimatrixNash
open BimatrixStageOne (two ZeroOrOne ColumnCovered)
open ReBimatrix (SmallPayoff nonzeroCount)

def RowShape (row : List Rational) : Prop :=
  ((∀ q ∈ row, ZeroOrOne q) ∧ nonzeroCount row ≤ 3) ∨
    ((∀ q ∈ row, SmallPayoff q) ∧ row.countP (· == two) = 1 ∧ nonzeroCount row ≤ 2) ∨
    ((∀ q ∈ row, q = Rational.zero ∨ q = two) ∧ nonzeroCount row = 2)

def ColumnShape (col : List Rational) : Prop :=
  (∀ q ∈ col, SmallPayoff q) ∧ col.countP (· == two) ≤ 1 ∧ nonzeroCount col ≤ 4

/-- The two columns of a row with two twos have their unique ones at
different rows. -/
def PairedTwos (n : Nat) (m : PayoffMatrix) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, j ≠ k → m.entry i j = two → m.entry i k = two →
    ∃ r < n, ∃ s < n, r ≠ s ∧
      (∀ t < n, m.entry t j = Rational.one ↔ t = r) ∧
      (∀ t < n, m.entry t k = Rational.one ↔ t = s)

def CoveredMatrix (n : Nat) (m : PayoffMatrix) : Prop :=
  (∀ i < n, RowShape ((List.range n).map (m.entry i))) ∧
    (∀ j < n, ColumnShape ((List.range n).map fun i => m.entry i j)) ∧
    PairedTwos n m ∧ ColumnCovered n m

def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧ x.game.actionCount 0 = x.game.actionCount 1 ∧
    ∀ e ∈ x.game.edges, CoveredMatrix x.actionCount e.leftPayoff ∧ CoveredMatrix x.actionCount e.rightPayoff

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

def problem (accuracy : Nat → Rat) : Problem :=
  BimatrixWSNE.problemFor (WellFormed accuracy)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageTwo
