import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageOne

/-!
# Type-one single column simulation

For each column containing the large payoff K, add two gadget rows and
replace the column by three columns. The first two implement the local
bimatrix gadget, and the third carries the original column player's
payoffs. The original row player's payoffs are encoded in the first two
columns. Each unselected column keeps its original payoffs.

The payoff matrices are stored owner-first, so the matrix of the column
player uses column actions as its outer list. The two levels implement
the applications with K = 8 and K = 4.

## References

Batziou, Fearnley, Ghosh and Savani, Section 6.1 and Appendix C of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four)

inductive Level where
  | eight
  | four
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def Level.large : Level → Rational
  | .eight => ReBimatrix.eight
  | .four => BimatrixStageOne.four

def Level.half : Level → Rational
  | .eight => BimatrixStageOne.four
  | .four => two

inductive RowAction where
  | gadget (column : Nat) (second : Bool)
  | original (row : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

inductive ColumnAction where
  | first (column : Nat)
  | second (column : Nat)
  | trigger (column : Nat)
  | original (column : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def encodingPart (level : Level) (second : Bool) (q : Rational) : Rational :=
  if second then
    if q == level.large then level.half else if q == two then Rational.one else Rational.zero
  else if q == Rational.one then Rational.one else Rational.zero

def leftPayoff (level : Level) (m : PayoffMatrix) : RowAction → ColumnAction → Rational
  | .gadget j bit, .first k => if j == k && !bit then two else Rational.zero
  | .gadget j bit, .second k => if j == k && bit then Rational.one else Rational.zero
  | .gadget j _, .trigger k => if j == k then Rational.one else Rational.zero
  | .original i, .first j => encodingPart level false (m.entry i j)
  | .original i, .second j => encodingPart level true (m.entry i j)
  | .original i, .original j => m.entry i j
  | _, _ => Rational.zero

def rightPayoff (m : PayoffMatrix) : ColumnAction → RowAction → Rational
  | .first j, .gadget k bit => if j == k && bit then Rational.one else Rational.zero
  | .second j, .gadget k bit => if j == k && !bit then Rational.one else Rational.zero
  | .trigger j, .original i => m.entry j i
  | .original j, .original i => m.entry j i
  | _, _ => Rational.zero

def selectedColumn (level : Level) (m : PayoffMatrix) (j : Nat) : Bool :=
  m.any fun row => row[j]?.getD Rational.zero == level.large

def rowActions (selected : List Nat) (rows : List Unit) : List RowAction :=
  (selected.flatMap fun j => [.gadget j false, .gadget j true]) ++
    (List.range rows.length).map RowAction.original

def columnActions (selected untouched : List Nat) : List ColumnAction :=
  (selected.flatMap fun j => [.first j, .second j, .trigger j]) ++
    untouched.map ColumnAction.original

def simulate (level : Level) (rows columns : List Unit) (a b : PayoffMatrix) : Game :=
  let partition := (List.range columns.length).partition (selectedColumn level a)
  let newRows := rowActions partition.1 rows
  let newColumns := columnActions partition.1 partition.2
  ⟨[newRows.map fun _ => (), newColumns.map fun _ => ()],
    [⟨0, 1, newRows.map fun i => newColumns.map (leftPayoff level a i),
      newColumns.map fun j => newRows.map (rightPayoff b j)⟩]⟩

/-- Transposition of the players in owner-first storage. -/
def simulatePlayer (level : Level) (columnPlayer : Bool) (g : Game) : Game :=
  match g.actions, g.edges with
  | [rows, columns], [edge] =>
    if columnPlayer then
      match simulate level columns rows edge.rightPayoff edge.leftPayoff with
      | ⟨[newColumns, newRows], [output]⟩ =>
        ⟨[newRows, newColumns], [⟨0, 1, output.rightPayoff, output.leftPayoff⟩]⟩
      | _ => g
    else simulate level rows columns edge.leftPayoff edge.rightPayoff
  | _, _ => g

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
