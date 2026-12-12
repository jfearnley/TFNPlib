import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ResponseBounds

/-! # Payoff and mass decompositions for type-two recovery -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (sum_map_blocks)

def originalRowMass (rows : Nat) (x : RowAction → Rat) : Rat :=
  ((List.range rows).map fun i => x (.original i)).sum

def cutoff (ε : Rat) (y : ColumnAction → Rat) (j : Nat) : Rat :=
  if 18 * ε ≤ copyMass y j then y (.copy j .first) else 0

def columnWeight (selected : List Nat) (ε : Rat) (y : ColumnAction → Rat) (j : Nat) : Rat :=
  if j ∈ selected then cutoff ε y j else y (.original j)

def retainedColumnMass (selected untouched : List Nat) (y : ColumnAction → Rat) (ε : Rat) : Rat :=
  (selected.map (cutoff ε y)).sum + (untouched.map fun j => y (.original j)).sum

def uncutColumnMass (selected untouched : List Nat) (y : ColumnAction → Rat) : Rat :=
  (selected.map (fun j => y (.copy j .first))).sum + (untouched.map fun j => y (.original j)).sum

def coreColumnMass (selected untouched : List Nat) (y : ColumnAction → Rat) : Rat :=
  (selected.map (copyMass y)).sum + (untouched.map fun j => y (.original j)).sum

def rowCopyValue (a : PayoffMatrix) (y : ColumnAction → Rat) (i j : Nat) : Rat :=
  y (.copy j .first) * (encodingPart a i j .first).toRat +
    y (.copy j .second) * (encodingPart a i j .second).toRat +
    y (.copy j .third) * (encodingPart a i j .third).toRat

theorem columnMass_eq (selected untouched : List Nat) (y : ColumnAction → Rat) :
    ((columnActions selected untouched).map y).sum = coreColumnMass selected untouched y +
      (selected.map (fun j => y (.trigger j))).sum := by
  simp [columnActions, coreColumnMass, List.map_map, Function.comp_def, List.sum_append, sum_map_blocks, List.sum_map_add,
    show copyMass y = (fun j => y (.copy j .first) + y (.copy j .second) + y (.copy j .third)) from rfl]
  ac_rfl

theorem encoded_columnPayoff (b : PayoffMatrix) (selected : List Nat) (rows : Nat) (x : RowAction → Rat) (j : Nat) :
    let v := b.expected j rows (fun i => x (.original i))
    tablePayoff (rowActions selected rows) x (rightPayoff b (.trigger j)) = v ∧
      tablePayoff (rowActions selected rows) x (rightPayoff b (.original j)) = v := by
  simp [tablePayoff, PayoffMatrix.expected, rowActions, rightPayoff, sum_map_blocks, List.sum_append,
    List.map_map, Function.comp_def]

theorem original_rowPayoff (a : PayoffMatrix) (selected untouched : List Nat) (y : ColumnAction → Rat) (i : Nat) :
    tablePayoff (columnActions selected untouched) y (leftPayoff a (.original i)) =
      (selected.map (rowCopyValue a y i)).sum + (untouched.map fun j => y (.original j) * (a.entry i j).toRat).sum := by
  simp [tablePayoff, columnActions, leftPayoff, sum_map_blocks, List.sum_append, List.map_map,
    Function.comp_def, show rowCopyValue a y i = (fun j =>
      y (.copy j .first) * (encodingPart a i j .first).toRat +
      y (.copy j .second) * (encodingPart a i j .second).toRat +
      y (.copy j .third) * (encodingPart a i j .third).toRat) from rfl]
  ac_rfl

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
