import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageOne

/-!
# Type-two single-column simulation

Replace each column containing a two by three encoding columns and a
trigger, and add three gadget rows. Split the two over the last two
encoding columns. Assign the first two original ones to the first
encoding column and any third one to the second. Unselected columns
already have at most three ones on the type-two-ready inputs.

## References

Batziou, Fearnley, Ghosh and Savani, §6.3 and Appendix C of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS3).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

inductive Slot where
  | first
  | second
  | third
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def Slot.next : Slot → Slot
  | .first => .second
  | .second => .third
  | .third => .first

inductive RowAction where
  | gadget (column : Nat) (slot : Slot)
  | original (row : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

inductive ColumnAction where
  | copy (column : Nat) (slot : Slot)
  | trigger (column : Nat)
  | original (column : Nat)
  deriving DecidableEq, PTime.Encoding.BinaryEncoding

def selectedColumn (m : PayoffMatrix) (j : Nat) : Bool :=
  m.any fun row => row[j]?.getD Rational.zero == two

def hasTwoOnes (leadingRows : PayoffMatrix) (column : Nat) : Bool :=
  match leadingRows with
  | [] => false
  | row :: rest =>
    if row[column]?.getD Rational.zero == Rational.one then
      rest.any fun r => r[column]?.getD Rational.zero == Rational.one
    else hasTwoOnes rest column

def encodingPart (a : PayoffMatrix) (i j : Nat) (slot : Slot) : Rational :=
  let q := a.entry i j
  if q == two then
    if slot == .first then Rational.zero else Rational.one
  else if q == Rational.one then
    let destination := if hasTwoOnes (a.take i) j then Slot.second else Slot.first
    if slot == destination then Rational.one else Rational.zero
  else Rational.zero

def leftPayoff (a : PayoffMatrix) : RowAction → ColumnAction → Rational
  | .gadget j slot, .copy k target => if j == k && slot == target then Rational.one else Rational.zero
  | .gadget j _, .trigger k => if j == k then Rational.one else Rational.zero
  | .original i, .copy j slot => encodingPart a i j slot
  | .original i, .original j => a.entry i j
  | _, _ => Rational.zero

def rightPayoff (b : PayoffMatrix) : ColumnAction → RowAction → Rational
  | .copy j target, .gadget k slot => if j == k && slot.next == target then Rational.one else Rational.zero
  | .trigger j, .original i => b.entry j i
  | .original j, .original i => b.entry j i
  | _, _ => Rational.zero

def rowActions (selected : List Nat) (rows : Nat) : List RowAction :=
  (selected.flatMap fun j => [.gadget j .first, .gadget j .second, .gadget j .third]) ++
    (List.range rows).map RowAction.original

def columnActions (selected untouched : List Nat) : List ColumnAction :=
  (selected.flatMap fun j => [.copy j .first, .copy j .second, .copy j .third, .trigger j]) ++
    untouched.map ColumnAction.original

def simulate (rows columns : List Unit) (a b : PayoffMatrix) : Game :=
  let parts := (List.range columns.length).partition (selectedColumn a)
  let rs := rowActions parts.1 rows.length
  let cs := columnActions parts.1 parts.2
  ⟨[rs.map fun _ => (), cs.map fun _ => ()],
    [⟨0, 1, rs.map fun i => cs.map (leftPayoff a i), cs.map fun j => rs.map (rightPayoff b j)⟩]⟩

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

theorem rowActions_length (selected : List Nat) (rows : Nat) :
    (rowActions selected rows).length = 3 * selected.length + rows := by
  simp [rowActions, List.length_flatMap, Nat.mul_comm]

theorem columnActions_length (selected untouched : List Nat) :
    (columnActions selected untouched).length = 4 * selected.length + untouched.length := by
  simp [columnActions, List.length_flatMap, Nat.mul_comm]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
