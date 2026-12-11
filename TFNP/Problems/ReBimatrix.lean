import TFNP.Problems.SparseWinLoseBimatrixWSNE

/-!
# Well-supported equilibrium in restricted {0,1,2,8} bimatrix games

Both payoff matrices are square and satisfy the row and column conditions
below. The stored matrices use each player's own action as the row index,
so the column player's matrix is the transpose of the paper's B.
The tolerance is fixed by the number of actions per player.

## References

Batziou, Fearnley, Ghosh and Savani, Definition 5.2 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.ReBimatrix

open Polymatrix BimatrixNash

def eight : Rational := ⟨8, 1⟩

def SmallPayoff (q : Rational) : Prop :=
  q = Rational.zero ∨ q = Rational.one ∨ q = (⟨2, 1⟩ : Rational)

def nonzeroCount (line : List Rational) : Nat := line.countP (·.numerator != 0)

/-- At most three small nonzero payoffs, or exactly two eights. -/
def RowShape (row : List Rational) : Prop :=
  ((∀ q ∈ row, SmallPayoff q) ∧ nonzeroCount row ≤ 3) ∨
    ((∀ q ∈ row, q = Rational.zero ∨ q = eight) ∧ nonzeroCount row = 2)

/-- One or two ones, or a single eight and at most two small payoffs. -/
def ColumnShape (col : List Rational) : Prop :=
  ((∀ q ∈ col, q = Rational.zero ∨ q = Rational.one) ∧ 1 ≤ nonzeroCount col ∧ nonzeroCount col ≤ 2) ∨
    ((∀ q ∈ col, SmallPayoff q ∨ q = eight) ∧ col.countP (·.numerator == 8) = 1 ∧ nonzeroCount col ≤ 3)

def MatrixShape (n : Nat) (m : PayoffMatrix) : Prop :=
  (∀ a < n, RowShape ((List.range n).map (m.entry a))) ∧
    ∀ b < n, ColumnShape ((List.range n).map fun a => m.entry a b)

def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧
    x.game.actionCount 0 = x.game.actionCount 1 ∧
    ∀ e ∈ x.game.edges, MatrixShape x.actionCount e.leftPayoff ∧ MatrixShape x.actionCount e.rightPayoff

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

def problem (accuracy : Nat → Rat) : Problem :=
  SparseWinLoseBimatrixWSNE.problemFor (WellFormed accuracy)

end TFNP.ReBimatrix
