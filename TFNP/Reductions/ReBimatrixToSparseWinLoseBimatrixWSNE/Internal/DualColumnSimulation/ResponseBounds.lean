import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.GadgetEquilibrium
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.InputConditions

/-! # Response payoff bounds for the dual simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (exists_large_payoff)

/-- Each player has payoffs between zero and two, with a response of
payoff at least one to each opposing pure action. -/
structure SourcePayoffs (rows columns : Nat) (a b : PayoffMatrix) : Prop where
  activeBounds : ∀ i < rows, ∀ j < columns, 0 ≤ (a.entry i j).toRat ∧ (a.entry i j).toRat ≤ 2
  passiveBounds : ∀ j < columns, ∀ i < rows, 0 ≤ (b.entry j i).toRat ∧ (b.entry j i).toRat ≤ 2
  activeCoverage : ∀ j < columns, ∃ i < rows, 1 ≤ (a.entry i j).toRat
  passiveCoverage : ∀ i < rows, ∃ j < columns, 1 ≤ (b.entry j i).toRat

variable {rows columns : Nat} {a b : PayoffMatrix}

private theorem active_nonnegative (source : SourcePayoffs rows columns a b)
    (r : RowAction) (hr : r ∈ rowsFor rows columns a) (c : ColumnAction)
    (hc : c ∈ columnsFor rows columns a) : 0 ≤ (leftPayoff a r c).toRat := by
  cases r <;> cases c <;> simp only [leftPayoff]
  all_goals first
    | exact le_refl 0
    | (split <;> simp [two_toRat])
    | exact (source.activeBounds _ ((rowAction_mem_iff _ _ _).mp hr) _
        (mem_untouchedColumns.mp ((columnAction_mem_iff _ _ _).mp hc)).1).1

private theorem passive_nonnegative (source : SourcePayoffs rows columns a b)
    (c : ColumnAction) (hc : c ∈ columnsFor rows columns a) (r : RowAction)
    (hr : r ∈ rowsFor rows columns a) : 0 ≤ (rightPayoff b c r).toRat := by
  cases c with
  | trigger p side =>
      cases r with
      | gadget => simp [rightPayoff]
      | original =>
        exact (source.passiveBounds _ (pair_column_lt ((columnAction_mem_iff _ _ _).mp hc) side)
          _ ((rowAction_mem_iff _ _ _).mp hr)).1
  | original =>
      cases r with
      | gadget => simp [rightPayoff]
      | original =>
        exact (source.passiveBounds _ (mem_untouchedColumns.mp ((columnAction_mem_iff _ _ _).mp hc)).1
          _ ((rowAction_mem_iff _ _ _).mp hr)).1
  | sum | part => cases r <;> simp only [rightPayoff] <;> (first | exact le_refl 0 | split <;> simp)

theorem active_coverage (source : SourcePayoffs rows columns a b)
    (c : ColumnAction) (hc : c ∈ columnsFor rows columns a) :
    ∃ r ∈ rowsFor rows columns a, 1 ≤ (leftPayoff a r c).toRat := by
  have member := (columnAction_mem_iff _ _ _).mp hc
  cases c with
  | sum i =>
      obtain ⟨p, hp, rfl⟩ := member
      exact ⟨.gadget p.row false false, gadget_mem hp false false, by simp [leftPayoff]⟩
  | part p side => exact ⟨.gadget p.row false true, gadget_mem member false true, by simp [leftPayoff]⟩
  | trigger p side => exact ⟨.gadget p.row side false, gadget_mem member side false, by simp [leftPayoff]⟩
  | original j =>
      obtain ⟨i, hi, covers⟩ := source.activeCoverage j (mem_untouchedColumns.mp member).1
      exact ⟨.original i, (rowAction_mem_iff _ _ _).mpr hi, covers⟩

theorem passive_coverage (source : SourcePayoffs rows columns a b)
    (r : RowAction) (hr : r ∈ rowsFor rows columns a) :
    ∃ c ∈ columnsFor rows columns a, 1 ≤ (rightPayoff b c r).toRat := by
  have member := (rowAction_mem_iff _ _ _).mp hr
  cases r with
  | gadget i side second =>
      obtain ⟨p, hp, rfl⟩ := member
      cases second
      · exact ⟨.part p side, part_mem hp side, by simp [rightPayoff]⟩
      · exact ⟨.sum p.row, sum_mem hp, by simp [rightPayoff]⟩
  | original i =>
      obtain ⟨j, hj, covers⟩ := source.passiveCoverage i member
      rcases originalColumn_cases (selected := pairs rows columns a) hj with untouched | ⟨p, hp, side, eq⟩
      · exact ⟨.original j, (columnAction_mem_iff _ _ _).mpr untouched, covers⟩
      · exact ⟨.trigger p side, trigger_mem hp side, by simpa only [rightPayoff, eq] using covers⟩

theorem pair_row_witness {y : ColumnAction → Rat} {p : Pair}
    (source : SourcePayoffs rows columns a b) (hp : p ∈ pairs rows columns a)
    (nonnegative : ∀ c ∈ columnsFor rows columns a, 0 ≤ y c) :
    2 * y (.sum p.row) ≤ tablePayoff (columnsFor rows columns a) y (leftPayoff a (.original p.row)) := by
  have own : RowAction.original p.row ∈ rowsFor rows columns a :=
    (rowAction_mem_iff _ _ _).mpr (pairs_info hp).1
  have included := List.single_le_sum (l := (columnsFor rows columns a).map
    (fun j => y j * (leftPayoff a (.original p.row) j).toRat)) (by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact mul_nonneg (nonnegative _ hj) (active_nonnegative source _ own _ hj))
    (y (.sum p.row) * (leftPayoff a (.original p.row) (.sum p.row)).toRat)
    (List.mem_map.mpr ⟨.sum p.row, sum_mem hp, rfl⟩)
  simpa only [tablePayoff, leftPayoff, beq_self_eq_true, ite_true, two_toRat, mul_comm] using included

theorem response_floors {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (source : SourcePayoffs rows columns a b) (npos : 0 < max rows columns)
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows columns a b ε x y) :
    (∃ i ∈ rowsFor rows columns a,
      1 / (5 * (max rows columns : Rat)) ≤ tablePayoff (columnsFor rows columns a) y (leftPayoff a i)) ∧
    ∃ j ∈ columnsFor rows columns a,
      1 / (5 * (max rows columns : Rat)) ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j) := by
  let n := max rows columns
  let selected := pairs rows columns a
  have count : selected.length ≤ rows := by
    simpa only [selected, pairs, List.length_range] using
      List.length_filterMap_le (rowPair columns a) (List.range rows)
  have rowBound : rows ≤ n := le_max_left ..
  have colBound : columns ≤ n := le_max_right ..
  have rsize : (rowsFor rows columns a).length ≤ 5 * n := by
    change (rowActions selected rows).length ≤ _
    rw [rowActions_length]
    omega
  have csize : (columnsFor rows columns a).length ≤ 5 * n := by
    change (columnActions selected (untouchedColumns selected columns)).length ≤ _
    rw [columnActions_length]
    have sum := untouchedColumns_length shape
    change 2 * selected.length + (untouchedColumns selected columns).length = columns at sum
    omega
  have positive : 0 < 5 * n := by omega
  have left := exists_large_payoff _ _ (leftPayoff a) y _ positive csize
    eq.rightNonnegative eq.rightSum (active_nonnegative source) (active_coverage source)
  have right := exists_large_payoff _ _ (rightPayoff b) x _ positive rsize
    eq.leftNonnegative eq.leftSum (passive_nonnegative source) (passive_coverage source)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, n, Nat.cast_max] using And.intro left right

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
