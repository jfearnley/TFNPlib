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

private theorem matrixCheck_entry (matrix : PayoffMatrix) (columns a b : Nat)
    (checked : matrixCheck matrix columns = true) :
    matrix.entry a b = Rational.zero ∨ matrix.entry a b = Rational.one := by
  cases rowEq : matrix[a]? with
  | none => simp [PayoffMatrix.entry, rowEq]
  | some row =>
    cases entryEq : row[b]? with
    | none => simp [PayoffMatrix.entry, rowEq, entryEq]
    | some q =>
      have rows := (Bool.and_eq_true_iff.mp checked).1
      have rowChecked := List.all_eq_true.mp rows row (List.mem_of_getElem? rowEq)
      have valueChecked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rowChecked).1 q
        (List.mem_of_getElem? entryEq)
      simpa only [PayoffMatrix.entry, rowEq, entryEq, Option.getD_some, Bool.or_eq_true,
        beq_iff_eq] using valueChecked

/-- The sparse win–lose check entails the entrywise payoff bounds used
by the Nash-to-well-supported conversion. -/
theorem payoffMatrices_unit (g : Game) (e : Edge) (two : g.actions.length = 2)
    (edges : g.edges = [e]) (sparse : isSparseWinLose g = true) :
    (∀ a b, InUnit (e.leftPayoff.entry a b).toRat) ∧
      (∀ a b, InUnit (e.rightPayoff.entry a b).toRat) := by
  obtain ⟨row, column, actions⟩ := List.length_eq_two.mp two
  simp only [isSparseWinLose, actions, edges, Bool.and_eq_true] at sparse
  have unit {q : Rational} (value : q = Rational.zero ∨ q = Rational.one) : InUnit q.toRat := by
    rcases value with rfl | rfl <;> simp [InUnit]
  exact ⟨fun a b => unit (matrixCheck_entry _ _ a b sparse.1.2),
    fun a b => unit (matrixCheck_entry _ _ a b sparse.2)⟩

end TFNP.SparseWinLoseBimatrix
