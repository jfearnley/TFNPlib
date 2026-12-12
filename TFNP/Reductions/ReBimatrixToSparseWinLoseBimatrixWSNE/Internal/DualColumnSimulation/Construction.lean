import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageTwo

/-!
# Dual column simulation

For each row with two twos, replace its two columns by a block of five,
and add two blocks of two gadget rows. The first three columns encode
the active player's payoffs. The last two carry the passive player's
original payoffs. All original rows are retained in the encoding block.
The two payoff matrices are stored owner-first.

## References

Batziou, Fearnley, Ghosh and Savani, §6.2 and Appendix C of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

structure Pair where
  row : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def Pair.column (p : Pair) (right : Bool) : Nat :=
  if right then p.right else p.left

def rowPair (columns : Nat) (a : PayoffMatrix) (i : Nat) : Option Pair :=
  match (List.range columns).filter (fun j => a.entry i j == two) with
  | [j, k] => some ⟨i, j, k⟩
  | _ => none

def pairs (rows columns : Nat) (a : PayoffMatrix) : List Pair :=
  (List.range rows).filterMap (rowPair columns a)

def untouchedColumns (selected : List Pair) (columns : Nat) : List Nat :=
  let replaced := selected.flatMap fun p => [p.left, p.right]
  (List.range columns).filter fun j => !replaced.contains j

inductive RowAction where
  | gadget (row : Nat) (rightBlock secondRow : Bool)
  | original (row : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

inductive ColumnAction where
  | sum (row : Nat)
  | part (pair : Pair) (right : Bool)
  | trigger (pair : Pair) (right : Bool)
  | original (column : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def rowActions (selected : List Pair) (rows : Nat) : List RowAction :=
  (selected.flatMap fun p =>
    [.gadget p.row false false, .gadget p.row false true,
     .gadget p.row true false, .gadget p.row true true]) ++
    (List.range rows).map RowAction.original

def columnActions (selected : List Pair) (untouched : List Nat) : List ColumnAction :=
  (selected.flatMap fun p =>
    [.sum p.row, .part p false, .part p true, .trigger p false, .trigger p true]) ++
    untouched.map ColumnAction.original

def leftPayoff (a : PayoffMatrix) : RowAction → ColumnAction → Rational
  | .gadget i _ secondRow, .sum k =>
      if i == k && !secondRow then Rational.one else Rational.zero
  | .gadget i _ secondRow, .part p _ =>
      if i == p.row && secondRow then Rational.one else Rational.zero
  | .gadget i rightBlock _, .trigger p right =>
      if i == p.row && rightBlock == right then Rational.one else Rational.zero
  | .original i, .sum k => if i == k then two else Rational.zero
  | .original i, .part p right =>
      if a.entry i (p.column right) == Rational.one then Rational.one else Rational.zero
  | .original i, .original j => a.entry i j
  | _, _ => Rational.zero

def rightPayoff (b : PayoffMatrix) : ColumnAction → RowAction → Rational
  | .sum k, .gadget i _ secondRow =>
      if i == k && secondRow then Rational.one else Rational.zero
  | .part p right, .gadget i rightBlock secondRow =>
      if i == p.row && rightBlock == right && !secondRow then Rational.one else Rational.zero
  | .trigger p right, .original i => b.entry (p.column right) i
  | .original j, .original i => b.entry j i
  | _, _ => Rational.zero

def simulate (rows columns : List Unit) (a b : PayoffMatrix) : Game :=
  let selected := pairs rows.length columns.length a
  let newRows := rowActions selected rows.length
  let newColumns := columnActions selected (untouchedColumns selected columns.length)
  ⟨[newRows.map fun _ => (), newColumns.map fun _ => ()],
    [⟨0, 1, newRows.map fun i => newColumns.map (leftPayoff a i),
      newColumns.map fun j => newRows.map (rightPayoff b j)⟩]⟩

/-- Simulate either player in the game's owner-first representation. -/
def simulatePlayer (columnPlayer : Bool) (g : Game) : Game :=
  match g.actions, g.edges with
  | [rows, columns], [edge] =>
    if columnPlayer then
      match simulate columns rows edge.rightPayoff edge.leftPayoff with
      | ⟨[newColumns, newRows], [output]⟩ =>
        ⟨[newRows, newColumns], [⟨0, 1, output.rightPayoff, output.leftPayoff⟩]⟩
      | _ => g
    else simulate rows columns edge.leftPayoff edge.rightPayoff
  | _, _ => g

theorem rowActions_length (selected : List Pair) (rows : Nat) :
    (rowActions selected rows).length = 4 * selected.length + rows := by
  simp [rowActions, List.length_flatMap, Nat.mul_comm]

theorem columnActions_length (selected : List Pair) (untouched : List Nat) :
    (columnActions selected untouched).length = 5 * selected.length + untouched.length := by
  simp [columnActions, List.length_flatMap, Nat.mul_comm]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
