import TFNP.Reductions.DualColumnSimulation.MassBounds

/-! # Original columns and their simulated representatives -/

namespace TFNP.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

/-- The simulated action carrying the recovered probability of an original column. -/
def probabilityColumn (selected : List Pair) (j : Nat) : ColumnAction :=
  match selected.find? (fun p => p.left == j || p.right == j) with
  | none => .original j
  | some p => .part p (p.right == j)

def columnWeight (selected : List Pair) (ε : Rat) (y : ColumnAction → Rat) (j : Nat) : Rat :=
  match probabilityColumn selected j with
  | .part p side => cutoff ε (y (.part p side))
  | c => y c

theorem probabilityColumn_untouched {selected : List Pair} {columns j : Nat}
    (hj : j ∈ untouchedColumns selected columns) : probabilityColumn selected j = .original j := by
  unfold probabilityColumn
  have absent := (mem_untouchedColumns.mp hj).2
  rw [List.find?_eq_none.mpr (by
    intro p hp
    simp [show p.left ≠ j from absent p hp false, show p.right ≠ j from absent p hp true])]

theorem probabilityColumn_part {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    {p : Pair} (hp : p ∈ pairs rows columns a) (side : Bool) :
    probabilityColumn (pairs rows columns a) (p.column side) = .part p side := by
  unfold probabilityColumn
  cases found : (pairs rows columns a).find? (fun q => q.left == p.column side || q.right == p.column side) with
  | none =>
      have absent := List.find?_eq_none.mp found p hp
      cases side <;> simp [Pair.column] at absent
  | some q =>
      have hq := List.mem_of_find?_eq_some found
      have matchFound := List.find?_some found
      simp only [Bool.or_eq_true, beq_iff_eq] at matchFound
      have same : q = p := by
        rcases matchFound with left | right
        · exact pairs_eq_of_column_eq (l := false) shape hq hp left
        · exact pairs_eq_of_column_eq (l := true) shape hq hp right
      subst q
      have distinct := (pairs_info hp).2.2.2.1.symm
      cases side <;> simp [Pair.column, distinct]

theorem sum_source_columns {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (f : Nat → Rat) :
    ((List.range columns).map f).sum =
      ((pairs rows columns a).map (fun p => f p.left + f p.right)).sum +
      ((untouchedColumns (pairs rows columns a) columns).map f).sum := by
  have perm := ((columnPartition_perm shape).map f).sum_eq.symm
  simpa only [List.map_append, List.sum_append, sum_map_blocks, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using perm

theorem columnWeight_sum {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (ε : Rat) (y : ColumnAction → Rat) :
    ((List.range columns).map (columnWeight (pairs rows columns a) ε y)).sum =
      retainedColumnMass (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns) y ε := by
  rw [sum_source_columns shape, retainedColumnMass]
  congr 1 <;> congr 1
  · apply List.map_congr_left
    intro p hp
    have left := probabilityColumn_part shape hp false
    have right := probabilityColumn_part shape hp true
    change probabilityColumn (pairs rows columns a) p.left = _ at left
    change probabilityColumn (pairs rows columns a) p.right = _ at right
    simp [columnWeight, left, right]
  · exact List.map_congr_left (fun j hj => by simp [columnWeight, probabilityColumn_untouched hj])

/-- Every original column has an equal-payoff representative against the
unscaled original row weights. That representative is supported whenever
the recovered weight of the source column is positive. -/
theorem column_representative {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
    {x : RowAction → Rat} {y : ColumnAction → Rat}
    (source : SourcePayoffs rows columns a b)
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    {j : Nat} (hj : j < columns) :
    ∃ c ∈ columnsFor rows columns a,
      tablePayoff (rowsFor rows columns a) x (rightPayoff b c) = b.expected j rows (fun i => x (.original i)) ∧
      (0 < columnWeight (pairs rows columns a) ε y j → 0 < y c) := by
  let selected := pairs rows columns a
  rcases originalColumn_cases (selected := selected) hj with untouched | ⟨p, hp, side, rfl⟩
  · refine ⟨.original j, (columnAction_mem_iff _ _ _).mpr untouched,
      original_columnPayoff b selected rows x j, ?_⟩
    change j ∈ untouchedColumns (pairs rows columns a) columns at untouched
    simpa only [columnWeight, probabilityColumn_untouched untouched] using fun h : 0 < y (.original j) => h
  · refine ⟨.trigger p side, trigger_mem hp side, trigger_columnPayoff b selected rows x p side, ?_⟩
    intro plays
    have kept : 3 * ε ≤ y (.part p side) := by
      by_contra! lost
      simp [columnWeight, probabilityColumn_part shape hp, cutoff, not_le.mpr lost] at plays
    have positive : 0 < y (.part p side) := by
      simpa [columnWeight, probabilityColumn_part shape hp, cutoff, kept] using plays
    exact retained_part_plays_trigger eq nonnegative alternative hp side positive kept
      (pair_row_witness source hp eq.rightNonnegative)

end TFNP.DualColumnSimulation
