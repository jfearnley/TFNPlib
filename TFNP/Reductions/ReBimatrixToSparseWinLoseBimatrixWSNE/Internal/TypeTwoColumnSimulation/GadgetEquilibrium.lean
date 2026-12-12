import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Layout
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Payoffs

/-! # Balancing the three copy columns in a type-two gadget -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two)
open DualColumnSimulation (sum_map_blocks)

abbrev SimulationEquilibrium (selected untouched : List Nat) (rows : Nat) (a b : PayoffMatrix) (ε : Rat)
    (x : RowAction → Rat) (y : ColumnAction → Rat) : Prop :=
  TableEquilibrium (rowActions selected rows) (columnActions selected untouched) (leftPayoff a) (rightPayoff b) ε x y

theorem gadget_rowPayoff (a : PayoffMatrix) (selected untouched : List Nat) (y : ColumnAction → Rat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    tablePayoff (columnActions selected untouched) y (leftPayoff a (.gadget j slot)) =
      y (.copy j slot) + y (.trigger j) := by
  unfold tablePayoff columnActions
  rw [List.map_append, List.sum_append, sum_map_blocks, List.sum_map_eq_nsmul_single j]
  · rw [List.count_eq_one_of_mem unique member, one_nsmul]
    cases slot <;> simp [leftPayoff, List.map_map, Function.comp_def]
  · intro k different _
    simp [leftPayoff, Ne.symm different]

theorem next_columnPayoff (b : PayoffMatrix) (selected : List Nat) (rows : Nat) (x : RowAction → Rat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    tablePayoff (rowActions selected rows) x (rightPayoff b (.copy j slot.next)) = x (.gadget j slot) := by
  unfold tablePayoff rowActions
  rw [List.map_append, List.sum_append, sum_map_blocks, List.sum_map_eq_nsmul_single j]
  · rw [List.count_eq_one_of_mem unique member, one_nsmul]
    cases slot <;> simp [rightPayoff, Slot.next, List.map_map, Function.comp_def]
  · intro k different _
    simp [rightPayoff, Ne.symm different]

theorem column_zero_of_payoff_zero {selected untouched : List Nat} {rows : Nat} {a b : PayoffMatrix}
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium selected untouched rows a b ε x y)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {c : ColumnAction} (member : c ∈ columnActions selected untouched)
    (zero : tablePayoff (rowActions selected rows) x (rightPayoff b c) = 0) : y c = 0 := by
  apply le_antisymm _ (eq.rightNonnegative c member)
  by_contra! positive
  obtain ⟨d, hd, above⟩ := alternative
  have gap := eq.rightDeviation c member d hd positive
  rw [zero, sub_zero] at gap
  exact (not_lt_of_ge gap) above

/-- A gap greater than the tolerance would exclude the row for the
smaller copy and then exclude both other columns along the cycle. -/
theorem copies_balanced {selected untouched : List Nat} {rows : Nat} {a b : PayoffMatrix}
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium selected untouched rows a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (left right : Slot) :
    y (.copy j right) - y (.copy j left) ≤ ε := by
  have rowMem (slot : Slot) : RowAction.gadget j slot ∈ rowActions selected rows :=
    (rowAction_mem_iff _ _ _).mpr member
  have colMem (slot : Slot) : ColumnAction.copy j slot ∈ columnActions selected untouched :=
    (columnAction_mem_iff _ _ _).mpr member
  have exclude (small big : Slot) (gap : ε < y (.copy j big) - y (.copy j small)) :
      y (.copy j small.next) = 0 := by
    have rowZero : x (.gadget j small) = 0 := by
      apply le_antisymm _ (eq.leftNonnegative _ (rowMem small))
      by_contra! positive
      have dev := eq.leftDeviation _ (rowMem small) _ (rowMem big) positive
      rw [gadget_rowPayoff a selected untouched y unique member big,
        gadget_rowPayoff a selected untouched y unique member small] at dev
      linarith
    exact column_zero_of_payoff_zero eq alternative (colMem small.next)
      ((next_columnPayoff b selected rows x unique member small).trans rowZero)
  by_contra! high
  have firstZero := exclude left right high
  have rightHigh : ε < y (.copy j right) := by linarith [eq.rightNonnegative _ (colMem left)]
  have secondZero : y (.copy j left.next.next) = 0 := exclude left.next right (by rwa [firstZero, sub_zero])
  cases left <;> cases right <;> simp only [Slot.next] at firstZero secondZero high rightHigh <;> linarith


def copyMass (y : ColumnAction → Rat) (j : Nat) : Rat :=
  y (.copy j .first) + y (.copy j .second) + y (.copy j .third)

theorem splitTwo_row_witness (a : PayoffMatrix) (selected untouched : List Nat) (rows : Nat)
    (y : ColumnAction → Rat) {i j : Nat} (hi : i < rows) (hj : j ∈ selected)
    (unique : (columnActions selected untouched).Nodup) (entryTwo : a.entry i j = two)
    (nonnegative : ∀ c ∈ columnActions selected untouched, 0 ≤ y c * (leftPayoff a (.original i) c).toRat) :
    ∃ r ∈ rowActions selected rows,
      y (.copy j .second) + y (.copy j .third) ≤ tablePayoff (columnActions selected untouched) y (leftPayoff a r) := by
  refine ⟨.original i, (rowAction_mem_iff _ _ _).mpr hi, ?_⟩
  let cs := columnActions selected untouched
  let f := fun c => y c * (leftPayoff a (.original i) c).toRat
  let copies : Finset ColumnAction := {.copy j .second, .copy j .third}
  have included : copies ⊆ cs.toFinset := by
    intro c hc
    simp only [copies, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> exact List.mem_toFinset.mpr ((columnAction_mem_iff _ _ _).mpr hj)
  have contribution : copies.sum f = y (.copy j .second) + y (.copy j .third) := by
    simp [copies, f, leftPayoff, encodingPart, entryTwo]
  change _ ≤ (cs.map f).sum
  rw [← List.sum_toFinset f unique, ← contribution]
  exact Finset.sum_le_sum_of_subset_of_nonneg included (fun c hc _ => nonnegative c (List.mem_toFinset.mp hc))

/-- An encoding row with a split two forces a supported trigger for
any positive copy block that survives the recovery cutoff. -/
theorem retained_block_plays_trigger {selected untouched : List Nat} {rows : Nat} {a b : PayoffMatrix}
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium selected untouched rows a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected)
    (positive : 0 < copyMass y j) (kept : 18 * ε ≤ copyMass y j)
    (witness : ∃ i ∈ rowActions selected rows,
      y (.copy j .second) + y (.copy j .third) ≤ tablePayoff (columnActions selected untouched) y (leftPayoff a i)) :
    0 < y (.trigger j) := by
  have triggerMem : ColumnAction.trigger j ∈ columnActions selected untouched :=
    (columnAction_mem_iff _ _ _).mpr member
  have rowMem (slot : Slot) : RowAction.gadget j slot ∈ rowActions selected rows :=
    (rowAction_mem_iff _ _ _).mpr member
  have copyMem (slot : Slot) : ColumnAction.copy j slot ∈ columnActions selected untouched :=
    (columnAction_mem_iff _ _ _).mpr member
  have balanced := copies_balanced eq nonnegative alternative unique member
  have third : 2 * ε < y (.copy j .third) := by
    unfold copyMass at positive kept
    by_cases exactEquilibrium : ε = 0
    · linarith only [balanced .third .first, balanced .third .second, positive, exactEquilibrium]
    · have strict : 0 < ε := lt_of_le_of_ne nonnegative (Ne.symm exactEquilibrium)
      linarith only [balanced .third .first, balanced .third .second, kept, strict]
  obtain ⟨i, hi, value⟩ := witness
  by_contra! stopped
  have triggerZero : y (.trigger j) = 0 := le_antisymm stopped (eq.rightNonnegative _ triggerMem)
  have rowZero (slot : Slot) : x (.gadget j slot) = 0 := by
    apply le_antisymm _ (eq.leftNonnegative _ (rowMem slot))
    by_contra! plays
    have gap := eq.leftDeviation _ (rowMem slot) i hi plays
    rw [gadget_rowPayoff a selected untouched y unique member slot, triggerZero, add_zero] at gap
    linarith only [gap, third, value, balanced .second slot]
  have copyZero (slot : Slot) : y (.copy j slot.next) = 0 :=
    column_zero_of_payoff_zero eq alternative (copyMem slot.next)
      ((next_columnPayoff b selected rows x unique member slot).trans (rowZero slot))
  have z₀ : y (.copy j .first) = 0 := copyZero .third
  have z₁ : y (.copy j .second) = 0 := copyZero .first
  have z₂ : y (.copy j .third) = 0 := copyZero .second
  simp [copyMass, z₀, z₁, z₂] at positive

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
