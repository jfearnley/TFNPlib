import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Payoffs

/-!
# Equilibrium conditions in a type-one gadget

A zero-payoff gadget column is excluded whenever some column earns
more than the tolerance. Comparing the two gadget rows then bounds
the imbalance between the first two column probabilities. A block
that survives the recovery cutoff must play its trigger.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

abbrev SimulationEquilibrium (level : Level) (selected untouched : List Nat) (rows : List Unit)
    (a b : PayoffMatrix) (ε : Rat) (x : RowAction → Rat) (y : ColumnAction → Rat) : Prop :=
  TableEquilibrium (rowActions selected rows) (columnActions selected untouched)
    (leftPayoff level a) (rightPayoff b) ε x y

def blockMass (y : ColumnAction → Rat) (j : Nat) : Rat := y (.first j) + y (.second j)

theorem gadgetRow_mem (selected : List Nat) (rows : List Unit) {j : Nat} (member : j ∈ selected)
    (bit : Bool) : RowAction.gadget j bit ∈ rowActions selected rows :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, member, by cases bit <;> simp⟩)

theorem originalRow_mem (selected : List Nat) (rows : List Unit) {i : Nat} (hi : i < rows.length) :
    RowAction.original i ∈ rowActions selected rows :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem gadgetColumns_mem (selected untouched : List Nat) {j : Nat} (member : j ∈ selected) :
    let cs := columnActions selected untouched
    ColumnAction.first j ∈ cs ∧ ColumnAction.second j ∈ cs ∧ ColumnAction.trigger j ∈ cs :=
  ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, member, by simp⟩),
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, member, by simp⟩),
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, member, by simp⟩)⟩

theorem originalColumn_mem (selected untouched : List Nat) {j : Nat} (member : j ∈ untouched) :
    ColumnAction.original j ∈ columnActions selected untouched :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j, member, rfl⟩)

theorem column_zero_of_payoff_zero {level : Level} {selected untouched : List Nat} {rows : List Unit}
    {a b : PayoffMatrix} {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level selected untouched rows a b ε x y)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {c : ColumnAction} (member : c ∈ columnActions selected untouched)
    (zero : tablePayoff (rowActions selected rows) x (rightPayoff b c) = 0) :
    y c = 0 := by
  apply le_antisymm _ (eq.rightNonnegative c member)
  by_contra! positive
  obtain ⟨d, hd, above⟩ := alternative
  have gap := eq.rightDeviation c member d hd positive
  rw [zero, sub_zero] at gap
  exact (not_lt_of_ge gap) above

theorem gadget_columns_balanced {level : Level} {selected untouched : List Nat} {rows : List Unit}
    {a b : PayoffMatrix} {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level selected untouched rows a b ε x y)
    (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) :
    |y (.second j) - 2 * y (.first j)| ≤ ε := by
  obtain ⟨first, second, _⟩ := gadgetColumns_mem selected untouched member
  have g0 := gadgetRow_mem selected rows member false
  have g1 := gadgetRow_mem selected rows member true
  have payoff₀ := gadget_rowPayoff level a selected untouched y unique member false
  have payoff₁ := gadget_rowPayoff level a selected untouched y unique member true
  simp only [Bool.false_eq_true, ite_false, ite_true] at payoff₀ payoff₁
  obtain ⟨c0, c1⟩ := gadget_columnPayoff b selected rows x unique member
  apply abs_le.mpr
  constructor
  · by_contra! high
    have zero : x (.gadget j true) = 0 := by
      apply le_antisymm _ (eq.leftNonnegative _ g1)
      by_contra! positive
      have gap := eq.leftDeviation _ g1 _ g0 positive
      rw [payoff₀, payoff₁] at gap
      linarith
    have zeroY := column_zero_of_payoff_zero eq alternative first (c0.trans zero)
    linarith [eq.rightNonnegative _ second]
  · by_contra! high
    have zero : x (.gadget j false) = 0 := by
      apply le_antisymm _ (eq.leftNonnegative _ g0)
      by_contra! positive
      have gap := eq.leftDeviation _ g0 _ g1 positive
      rw [payoff₀, payoff₁] at gap
      linarith
    have zeroY := column_zero_of_payoff_zero eq alternative second (c1.trans zero)
    linarith [eq.rightNonnegative _ first]

theorem surviving_block_plays_trigger {level : Level} {selected untouched : List Nat} {rows : List Unit}
    {a b : PayoffMatrix} {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level selected untouched rows a b ε x y)
    (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnActions selected untouched,
      ε < tablePayoff (rowActions selected rows) x (rightPayoff b c))
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected)
    (positive : 0 < blockMass y j) (kept : 11 * ε ≤ blockMass y j)
    (witness : ∃ i ∈ rowActions selected rows,
      2 * y (.second j) ≤ tablePayoff (columnActions selected untouched) y (leftPayoff level a i)) :
    0 < y (.trigger j) := by
  obtain ⟨first, second, trigger⟩ := gadgetColumns_mem selected untouched member
  have g0 := gadgetRow_mem selected rows member false
  have g1 := gadgetRow_mem selected rows member true
  have payoff₀ := gadget_rowPayoff level a selected untouched y unique member false
  have payoff₁ := gadget_rowPayoff level a selected untouched y unique member true
  simp only [Bool.false_eq_true, ite_false, ite_true] at payoff₀ payoff₁
  obtain ⟨c0, c1⟩ := gadget_columnPayoff b selected rows x unique member
  obtain ⟨lower, upper⟩ := abs_le.mp (gadget_columns_balanced eq nonnegative alternative unique member)
  obtain ⟨i, hi, beats⟩ := witness
  by_contra! noTrigger
  have zeroTrigger : y (.trigger j) = 0 := le_antisymm noTrigger (eq.rightNonnegative _ trigger)
  have strict : 7 * ε < blockMass y j := by
    by_cases h : ε = 0
    · simpa only [h, mul_zero] using positive
    · have : 0 < ε := lt_of_le_of_ne nonnegative (Ne.symm h)
      linarith
  have zero₀ : x (.gadget j false) = 0 := by
    apply le_antisymm _ (eq.leftNonnegative _ g0)
    by_contra! playing
    have gap := eq.leftDeviation _ g0 i hi playing
    rw [payoff₀, zeroTrigger] at gap
    unfold blockMass at kept strict
    linarith
  have zero₁ : x (.gadget j true) = 0 := by
    apply le_antisymm _ (eq.leftNonnegative _ g1)
    by_contra! playing
    have gap := eq.leftDeviation _ g1 i hi playing
    rw [payoff₁, zeroTrigger] at gap
    unfold blockMass at kept strict
    linarith
  have zeroFirst := column_zero_of_payoff_zero eq alternative first (c0.trans zero₁)
  have zeroSecond := column_zero_of_payoff_zero eq alternative second (c1.trans zero₀)
  simp [blockMass, zeroFirst, zeroSecond] at positive

/-- The first copy carries at least a quarter of a retained block's mass. -/
theorem retained_first_mass {y : ColumnAction → Rat} {j : Nat} {ε : Rat}
    (balanced : |y (.second j) - 2 * y (.first j)| ≤ ε)
    (kept : 11 * ε ≤ blockMass y j) (nonnegative : 0 ≤ ε) :
    blockMass y j / 4 ≤ y (.first j) := by
  have upper := (abs_le.mp balanced).2
  unfold blockMass at kept ⊢
  linarith

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
