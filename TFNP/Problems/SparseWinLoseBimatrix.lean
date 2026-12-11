import TFNP.Problems.BimatrixNash

/-!
# Approximate Nash equilibria in 3-sparse win–lose bimatrix games

An instance stores a two-player game and its rational tolerance, which is
determined by the larger action count. Payoffs are zero or one, with at most
three nonzero entries per row and column of each player's matrix. Each player's matrix is indexed by their own action first.

## References

Batziou, Fearnley, Ghosh and Savani, §3 and Corollary 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.SparseWinLoseBimatrix

open Polymatrix BimatrixNash

private def matrixCheck (matrix : PayoffMatrix) (columns : Nat) : Bool :=
  matrix.all (fun row =>
    row.all (fun q => q == Rational.zero || q == Rational.one) &&
      decide ((row.filter fun q => q.numerator != 0).length ≤ 3)) &&
  (List.range columns).all (fun column =>
    decide ((matrix.filter fun row => ((row[column]?).getD Rational.zero).numerator != 0).length ≤ 3))

/-- A game with two players and one interaction containing the two payoff matrices. -/
def isSparseWinLose (g : Game) : Bool :=
  match g.actions, g.edges with
  | [row, column], [edge] =>
      edge.left == 0 && edge.right == 1 &&
      matrixCheck edge.leftPayoff column.length && matrixCheck edge.rightPayoff row.length
  | _, _ => false

/-- Ordinary bimatrix instances with the paper's payoff and sparsity restrictions. -/
def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧ isSparseWinLose x.game = true

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := BimatrixNash.Answer

def problem (accuracy : Nat → Rat) : Problem :=
  BimatrixNash.problemFor (WellFormed accuracy)

end TFNP.SparseWinLoseBimatrix
