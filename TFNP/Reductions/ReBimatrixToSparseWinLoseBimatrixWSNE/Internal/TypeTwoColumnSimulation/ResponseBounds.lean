import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.GadgetEquilibrium
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.PassiveSparsity
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ShapeInputs

/-! # Response payoff floors for type-two equilibrium recovery -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (SourcePayoffs sum_map_blocks)
open BimatrixStageOne (ZeroOrOne)
open TypeOneColumnSimulation (exists_large_payoff partition_length)

abbrev rowsFor (rows columns : Nat) (a : PayoffMatrix) : List RowAction :=
  rowActions (columnPartition columns a).1 rows

abbrev columnsFor (columns : Nat) (a : PayoffMatrix) : List ColumnAction :=
  columnActions (columnPartition columns a).1 (columnPartition columns a).2

abbrev Equilibrium (rows columns : Nat) (a b : PayoffMatrix) (ε : Rat)
    (x : RowAction → Rat) (y : ColumnAction → Rat) : Prop :=
  SimulationEquilibrium (columnPartition columns a).1 (columnPartition columns a).2 rows a b ε x y

theorem selected_nodup (columns : Nat) (a : PayoffMatrix) : (columnPartition columns a).1.Nodup := by
  simp only [columnPartition, List.partition_eq_filter_filter]
  exact List.nodup_range.filter _

theorem untouched_nodup (columns : Nat) (a : PayoffMatrix) : (columnPartition columns a).2.Nodup := by
  simp only [columnPartition, List.partition_eq_filter_filter]
  exact List.nodup_range.filter _

variable {rows columns : Nat} {a b : PayoffMatrix}

theorem active_coverage (source : SourcePayoffs rows columns a b)
    (c : ColumnAction) (hc : c ∈ columnsFor columns a) :
    ∃ r ∈ rowsFor rows columns a, 1 ≤ (leftPayoff a r c).toRat := by
  have member := (columnAction_mem_iff _ _ _).mp hc
  cases c with
  | copy j slot => exact ⟨.gadget j slot, (rowAction_mem_iff _ _ _).mpr member, by simp [leftPayoff]⟩
  | trigger j => exact ⟨.gadget j .first, (rowAction_mem_iff _ _ _).mpr member, by simp [leftPayoff]⟩
  | original j =>
      obtain ⟨i, hi, pay⟩ := source.activeCoverage j (mem_untouched.mp member).1
      exact ⟨.original i, (rowAction_mem_iff _ _ _).mpr hi, pay⟩

private theorem active_nonneg (source : SourcePayoffs rows columns a b) (r : RowAction) (hr : r ∈ rowsFor rows columns a)
    (c : ColumnAction) (hc : c ∈ columnsFor columns a) : 0 ≤ (leftPayoff a r c).toRat := by
  cases r with
  | original i =>
      cases c with
      | original j => exact (source.activeBounds i ((rowAction_mem_iff _ _ _).mp hr)
          j (mem_untouched.mp ((columnAction_mem_iff _ _ _).mp hc)).1).1
      | copy j slot => rcases encoded_unit a i j slot with h | h <;> simp [leftPayoff, h]
      | trigger => simp [leftPayoff]
  | gadget j slot =>
      cases c <;> simp only [leftPayoff]
      all_goals first | exact (by simp : 0 ≤ Rational.zero.toRat) | split <;> simp

private theorem passive_nonneg (source : SourcePayoffs rows columns a b) (c : ColumnAction) (hc : c ∈ columnsFor columns a)
    (r : RowAction) (hr : r ∈ rowsFor rows columns a) : 0 ≤ (rightPayoff b c r).toRat := by
  cases r with
  | gadget i slot =>
      cases c <;> simp only [rightPayoff]
      all_goals first | exact (by simp : 0 ≤ Rational.zero.toRat) | split <;> simp
  | original i =>
      have inside := (rowAction_mem_iff _ _ _).mp hr
      cases c with
      | copy => simp [rightPayoff]
      | trigger j => exact (source.passiveBounds j (mem_selected.mp ((columnAction_mem_iff _ _ _).mp hc)).1 i inside).1
      | original j => exact (source.passiveBounds j (mem_untouched.mp ((columnAction_mem_iff _ _ _).mp hc)).1 i inside).1

theorem response_floors {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (source : SourcePayoffs rows columns a b) (npos : 0 < max rows columns) (eq : Equilibrium rows columns a b ε x y) :
    (∃ i ∈ rowsFor rows columns a,
      1 / (4 * ((max rows columns : Nat) : Rat)) ≤ tablePayoff (columnsFor columns a) y (leftPayoff a i)) ∧
    ∃ j ∈ columnsFor columns a,
      1 / (4 * ((max rows columns : Nat) : Rat)) ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j) := by
  let n := max rows columns
  let parts := columnPartition columns a
  have counts : parts.1.length + parts.2.length = columns := by
    simpa only [parts, columnPartition, List.length_range] using partition_length (List.range columns) (selectedColumn a)
  have rowBound : rows ≤ n := le_max_left ..
  have colBound : columns ≤ n := le_max_right ..
  have rsize : (rowsFor rows columns a).length ≤ 4 * n := by
    change (rowActions parts.1 rows).length ≤ _
    rw [rowActions_length]
    omega
  have csize : (columnsFor columns a).length ≤ 4 * n := by
    change (columnActions parts.1 parts.2).length ≤ _
    rw [columnActions_length]
    omega
  have pos : 0 < 4 * n := by omega
  have left := exists_large_payoff _ _ (leftPayoff a) y _ pos csize
    eq.rightNonnegative eq.rightSum (active_nonneg source) (active_coverage source)
  have right := exists_large_payoff _ _ (rightPayoff b) x _ pos rsize
    eq.leftNonnegative eq.leftSum (passive_nonneg source) (passive_coverage (a := a) source.passiveCoverage)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, n] using And.intro left right

theorem selected_witness {y : ColumnAction → Rat} {j : Nat} (length : a.length = rows)
    (source : SourcePayoffs rows columns a b) (hj : j ∈ (columnPartition columns a).1)
    (nonnegative : ∀ c ∈ columnsFor columns a, 0 ≤ y c) :
    ∃ r ∈ rowsFor rows columns a,
      y (.copy j .second) + y (.copy j .third) ≤ tablePayoff (columnsFor columns a) y (leftPayoff a r) := by
  obtain ⟨i, hi, value⟩ := (selectedColumn_iff a j).mp (mem_selected.mp hj).2
  have inside : i < rows := length ▸ hi
  have mem : RowAction.original i ∈ rowsFor rows columns a := (rowAction_mem_iff _ _ _).mpr inside
  exact splitTwo_row_witness a _ _ rows y inside hj (columnActions_nodup _ _ (selected_nodup _ _) (untouched_nodup _ _))
    value (fun c hc => mul_nonneg (nonnegative c hc) (active_nonneg source _ mem c hc))

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
