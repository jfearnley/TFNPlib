import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Layout

/-! # Expected payoff equations for the dual gadget -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

theorem rowAction_mem_iff (selected : List Pair) (rows : Nat) (r : RowAction) :
    r ∈ rowActions selected rows ↔ match r with
    | .gadget i _ _ => ∃ p ∈ selected, p.row = i
    | .original i => i < rows := by
  cases r with
  | gadget i side second => cases side <;> cases second <;> simp [rowActions, List.mem_flatMap, eq_comm]
  | original i => simp [rowActions, List.mem_flatMap]

theorem columnAction_mem_iff (selected : List Pair) (untouched : List Nat) (c : ColumnAction) :
    c ∈ columnActions selected untouched ↔ match c with
    | .sum i => ∃ p ∈ selected, p.row = i
    | .part p _ | .trigger p _ => p ∈ selected
    | .original j => j ∈ untouched := by
  cases c with
  | sum i => simp [columnActions, List.mem_flatMap, eq_comm]
  | part p side => cases side <;> simp [columnActions, List.mem_flatMap]
  | trigger p side => cases side <;> simp [columnActions, List.mem_flatMap]
  | original j => simp [columnActions, List.mem_flatMap]

theorem sum_map_blocks {α β : Type} (xs : List α) (g : α → List β) (f : β → Rat) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem two_toRat : two.toRat = 2 := by norm_num [two, Rational.toRat_eq_div]

theorem gadget_rowPayoff {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (untouched : List Nat)
    (y : ColumnAction → Rat) (side second : Bool) :
    tablePayoff (columnActions (pairs rows columns a) untouched) y
        (leftPayoff a (.gadget p.row side second)) =
      (if second then y (.part p false) + y (.part p true) else y (.sum p.row)) +
        y (.trigger p side) := by
  unfold tablePayoff columnActions
  rw [List.map_append, List.sum_append, sum_map_blocks, List.sum_map_eq_nsmul_single p]
  · rw [List.count_eq_one_of_mem (pairs_nodup _ _ _) hp, one_nsmul]
    cases side <;> cases second <;> simp [leftPayoff, List.map_map, Function.comp_def, add_assoc]
  · intro q different hq
    have rowNe : p.row ≠ q.row := fun eq => different (pairs_eq_of_row_eq hp hq eq).symm
    simp [leftPayoff, rowNe]

theorem part_columnPayoff {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (b : PayoffMatrix) (x : RowAction → Rat) (side : Bool) :
    tablePayoff (rowActions (pairs rows columns a) rows) x (rightPayoff b (.part p side)) =
      x (.gadget p.row side false) := by
  unfold tablePayoff rowActions
  rw [List.map_append, List.sum_append, sum_map_blocks, List.sum_map_eq_nsmul_single p]
  · rw [List.count_eq_one_of_mem (pairs_nodup _ _ _) hp, one_nsmul]
    cases side <;> simp [rightPayoff, List.map_map, Function.comp_def]
  · intro q different hq
    have rowNe : q.row ≠ p.row := fun eq => different (pairs_eq_of_row_eq hq hp eq)
    simp [rightPayoff, rowNe]

theorem sum_columnPayoff {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (b : PayoffMatrix) (x : RowAction → Rat) :
    tablePayoff (rowActions (pairs rows columns a) rows) x (rightPayoff b (.sum p.row)) =
      x (.gadget p.row false true) + x (.gadget p.row true true) := by
  unfold tablePayoff rowActions
  rw [List.map_append, List.sum_append, sum_map_blocks, List.sum_map_eq_nsmul_single p]
  · rw [List.count_eq_one_of_mem (pairs_nodup _ _ _) hp, one_nsmul]
    simp [rightPayoff, List.map_map, Function.comp_def]
  · intro q different hq
    have rowNe : q.row ≠ p.row := fun eq => different (pairs_eq_of_row_eq hq hp eq)
    simp [rightPayoff, rowNe]

theorem trigger_columnPayoff (b : PayoffMatrix) (selected : List Pair) (rows : Nat)
    (x : RowAction → Rat) (p : Pair) (side : Bool) :
    tablePayoff (rowActions selected rows) x (rightPayoff b (.trigger p side)) =
      ((List.range rows).map fun i => x (.original i) * (b.entry (p.column side) i).toRat).sum := by
  simp [tablePayoff, rowActions, rightPayoff, sum_map_blocks, List.sum_append, List.map_map, Function.comp_def]

theorem original_columnPayoff (b : PayoffMatrix) (selected : List Pair) (rows : Nat)
    (x : RowAction → Rat) (j : Nat) :
    tablePayoff (rowActions selected rows) x (rightPayoff b (.original j)) =
      ((List.range rows).map fun i => x (.original i) * (b.entry j i).toRat).sum := by
  simp [tablePayoff, rowActions, rightPayoff, sum_map_blocks, List.sum_append, List.map_map, Function.comp_def]

def rowContribution (a : PayoffMatrix) (y : ColumnAction → Rat) (i : Nat) (p : Pair) : Rat :=
  (if i = p.row then 2 * y (.sum p.row) else 0) +
    (if a.entry i p.left = Rational.one then y (.part p false) else 0) +
    (if a.entry i p.right = Rational.one then y (.part p true) else 0)

theorem original_rowPayoff (a : PayoffMatrix) (selected : List Pair) (untouched : List Nat)
    (y : ColumnAction → Rat) (i : Nat) :
    tablePayoff (columnActions selected untouched) y (leftPayoff a (.original i)) =
      (selected.map (rowContribution a y i)).sum +
      (untouched.map (fun j => y (.original j) * (a.entry i j).toRat)).sum := by
  rw [tablePayoff, columnActions, List.map_append, List.sum_append, sum_map_blocks]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro p _
    have bitContribution (q : Prop) [Decidable q] (z : Rat) :
        z * (if q then Rational.one else Rational.zero).toRat = (if q then z else 0) := by
      split <;> simp_all
    have sumContribution (q : Prop) [Decidable q] (z : Rat) :
        z * (if q then two else Rational.zero).toRat = (if q then 2 * z else 0) := by
      split <;> simp_all [two_toRat, mul_comm]
    simp [rowContribution, leftPayoff, Pair.column, bitContribution, sumContribution, add_assoc]
  · simp [List.map_map, Function.comp_def, leftPayoff]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
