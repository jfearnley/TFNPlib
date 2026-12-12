import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.GadgetEquilibrium
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.ShapeTransport

/-!
# Payoff slices of the passive matrix in the dual simulation

The original payoff slices keep the same nonzero entries. New rows
contain one or two units, and new columns each contain one unit.

## References

Batziou, Fearnley, Ghosh and Savani, Lemma 9 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (nonzeroPayoffs SameNonzero nonzeroPayoffs_perm)

theorem flatMap_at_pair {a : PayoffMatrix} {rows columns : Nat} {p : Pair} {α : Type}
    (hp : p ∈ pairs rows columns a) (f : Pair → List α)
    (empty : ∀ q ∈ pairs rows columns a, q.row ≠ p.row → f q = []) :
    (pairs rows columns a).flatMap f = f p := by
  let selected := pairs rows columns a
  have only (q : Pair) (hq : q ∈ selected) (different : q ≠ p) : f q = [] :=
    empty q hq (fun row => different (pairs_eq_of_row_eq hq hp row))
  have unique := pairs_nodup rows columns a
  change selected.Nodup at unique
  change p ∈ selected at hp
  change selected.flatMap f = _
  clear_value selected
  induction selected with
  | nil => simp at hp
  | cons q rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hp with rfl | later
    · rw [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr (fun k hk =>
        only k (List.mem_cons_of_mem _ hk) (fun same => absent (same ▸ hk))), List.append_nil]
    · rw [List.flatMap_cons, only q List.mem_cons_self (fun same => absent (same.symm ▸ later)), List.nil_append]
      exact ih (fun k hk => only k (List.mem_cons_of_mem _ hk)) tail later

theorem passive_original_row (b : PayoffMatrix) (selected : List Pair) (rows j : Nat) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff b (.original j))) =
      nonzeroPayoffs ((List.range rows).map (b.entry j)) := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    rightPayoff, List.map_map, Function.comp_def, Rational.zero]

theorem passive_trigger_row (b : PayoffMatrix) (selected : List Pair) (rows : Nat) (p : Pair) (side : Bool) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff b (.trigger p side))) =
      nonzeroPayoffs ((List.range rows).map (b.entry (p.column side))) := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    rightPayoff, List.map_map, Function.comp_def, Rational.zero]

theorem passive_sum_row {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (b : PayoffMatrix) :
    nonzeroPayoffs ((rowsFor rows columns a).map (rightPayoff b (.sum p.row))) = [Rational.one, Rational.one] := by
  simp only [rowsFor, rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [rightPayoff, different, Rational.zero])]
  simp [List.map_map, Function.comp_def, rightPayoff, Rational.zero, Rational.one]

theorem passive_part_row {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (b : PayoffMatrix) (side : Bool) :
    nonzeroPayoffs ((rowsFor rows columns a).map (rightPayoff b (.part p side))) = [Rational.one] := by
  simp only [rowsFor, rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [rightPayoff, different, Rational.zero])]
  cases side <;> simp [List.map_map, Function.comp_def, rightPayoff, Rational.zero, Rational.one]

theorem passive_original_column {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (b : PayoffMatrix) (i : Nat) :
    SameNonzero ((columnsFor rows columns a).map (fun c => rightPayoff b c (.original i)))
      ((List.range columns).map (fun j => b.entry j i)) := by
  let selected := pairs rows columns a
  let untouched := untouchedColumns selected columns
  have filterEq : nonzeroPayoffs ((columnActions selected untouched).map (fun c => rightPayoff b c (.original i))) =
      nonzeroPayoffs (((selected.flatMap fun p => [p.left, p.right]) ++ untouched).map fun j => b.entry j i) := by
    simp [columnActions, List.map_append, List.map_flatMap, nonzeroPayoffs, List.filter_append,
      List.filter_flatMap, List.map_map, Function.comp_def, rightPayoff, Rational.zero, Pair.column]
  change (nonzeroPayoffs ((columnActions selected untouched).map _)).Perm _
  rw [filterEq]
  exact nonzeroPayoffs_perm ((columnPartition_perm shape).map _)

theorem passive_gadget_column {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (b : PayoffMatrix) (side second : Bool) :
    nonzeroPayoffs ((columnsFor rows columns a).map (fun c => rightPayoff b c (.gadget p.row side second))) =
      [Rational.one] := by
  simp only [columnsFor, columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [rightPayoff, Ne.symm different, Rational.zero])]
  cases side <;> cases second <;> simp [List.map_map, Function.comp_def, rightPayoff, Rational.zero, Rational.one]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
