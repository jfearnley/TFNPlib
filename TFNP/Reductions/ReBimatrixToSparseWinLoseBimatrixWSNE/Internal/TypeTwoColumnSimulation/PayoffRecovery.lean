import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.MassBounds

/-! # Comparing simulated payoffs with the recovered strategies -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (SourcePayoffs two_toRat)
open BimatrixStageOne (two)
open TypeOneColumnSimulation (partition_perm)

variable {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
variable {x : RowAction → Rat} {y : ColumnAction → Rat}

theorem not_selected_of_untouched {j : Nat} (hj : j ∈ (columnPartition columns a).2) :
    j ∉ (columnPartition columns a).1 := fun h =>
  Bool.noConfusion ((mem_selected.mp h).2.symm.trans (mem_untouched.mp hj).2)

theorem columnWeight_sum (columns : Nat) (a : PayoffMatrix) (ε : Rat) (y : ColumnAction → Rat) :
    let parts := columnPartition columns a
    ((List.range columns).map (columnWeight parts.1 ε y)).sum =
      retainedColumnMass parts.1 parts.2 y ε := by
  dsimp only
  let parts := columnPartition columns a
  have perm := (partition_perm (List.range columns) (selectedColumn a)).map (columnWeight parts.1 ε y)
  rw [← perm.sum_eq, List.map_append, List.sum_append, retainedColumnMass]
  congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left
  · intro j hj
    exact ite_eq_left hj
  · intro j hj
    exact ite_eq_right (not_selected_of_untouched hj)

theorem column_representative (length : a.length = rows) (source : SourcePayoffs rows columns a b)
    (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c))
    {j : Nat} (hj : j < columns) :
    ∃ c ∈ columnsFor columns a,
      tablePayoff (rowsFor rows columns a) x (rightPayoff b c) =
        b.expected j rows (fun i => x (.original i)) ∧
      (0 < columnWeight (columnPartition columns a).1 ε y j → 0 < y c) := by
  let parts := columnPartition columns a
  have value := encoded_columnPayoff b parts.1 rows x j
  by_cases selected : j ∈ parts.1
  · refine ⟨.trigger j, (columnAction_mem_iff _ _ _).mpr selected, value.1, ?_⟩
    change 0 < columnWeight parts.1 ε y j → _
    rw [columnWeight, ite_eq_left selected]
    unfold cutoff
    split
    · rename_i kept
      intro positive
      have nonneg (s : Slot) : 0 ≤ y (.copy j s) :=
        eq.rightNonnegative _ ((columnAction_mem_iff _ _ _).mpr selected)
      have pos : 0 < copyMass y j := by unfold copyMass; linarith [nonneg .second, nonneg .third]
      exact retained_block_plays_trigger eq nonnegative alternative (selected_nodup _ _) selected
        pos kept (selected_witness length source selected eq.rightNonnegative)
    · simp
  · have untouched : j ∈ parts.2 := mem_untouched.mpr ⟨hj, Bool.eq_false_iff.mpr fun h =>
      selected (mem_selected.mpr ⟨hj, h⟩)⟩
    refine ⟨.original j, (columnAction_mem_iff _ _ _).mpr untouched, value.2, ?_⟩
    change 0 < columnWeight parts.1 ε y j → 0 < y (.original j)
    rw [columnWeight, ite_eq_right selected]
    exact id

private theorem rowCopyValue_error {i j : Nat} (small : ReBimatrix.SmallPayoff (a.entry i j))
    (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c))
    (hj : j ∈ (columnPartition columns a).1) :
    |rowCopyValue a y i j - cutoff ε y j * (a.entry i j).toRat| ≤ 16 * ε := by
  have balance := copies_balanced eq nonnegative alternative (selected_nodup _ _) hj
  obtain ⟨lossLower, lossUpper⟩ := cutoff_loss eq nonnegative alternative hj
  have zero_ne_one : Rational.zero ≠ Rational.one := by decide
  have zero_ne_two : Rational.zero ≠ two := by decide
  have one_ne_two : Rational.one ≠ two := by decide
  rcases small with zero | one | equalsTwo
  · simp [rowCopyValue, encodingPart, zero, zero_ne_one, zero_ne_two, nonnegative]
  · cases dest : hasTwoOnes (a.take i) j <;>
      simp [rowCopyValue, encodingPart, one, one_ne_two, dest] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [nonnegative, lossLower, lossUpper, balance .first .second, balance .second .first]
  · change a.entry i j = two at equalsTwo
    simp [rowCopyValue, encodingPart, equalsTwo, two_toRat]
    apply abs_le.mpr
    constructor <;> linarith only [nonnegative, lossLower, lossUpper, balance .first .second,
      balance .second .first, balance .first .third, balance .third .first]

theorem original_rowPayoff_error
    (shape : BimatrixStageThree.CoveredMatrix rows columns a)
    (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c))
    {i : Nat} (hi : i < rows) :
    let parts := columnPartition columns a
    |tablePayoff (columnsFor columns a) y (leftPayoff a (.original i)) -
      a.expected i columns (columnWeight parts.1 ε y)| ≤ 16 * (parts.1.length : Rat) * ε := by
  dsimp only
  let parts := columnPartition columns a
  let f := fun j => columnWeight parts.1 ε y j * (a.entry i j).toRat
  let copied := fun j => cutoff ε y j * (a.entry i j).toRat
  have sourceEq : a.expected i columns (columnWeight parts.1 ε y) = (parts.1.map copied).sum +
      (parts.2.map fun j => y (.original j) * (a.entry i j).toRat).sum := by
    have perm := (partition_perm (List.range columns) (selectedColumn a)).map f
    change ((List.range columns).map f).sum = _
    rw [← perm.sum_eq, List.map_append, List.sum_append]
    congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left
    · intro j hj
      change j ∈ parts.1 at hj
      simp only [f, copied, columnWeight, ite_eq_left hj]
    · intro j hj
      change j ∈ parts.2 at hj
      have absent : j ∉ parts.1 := not_selected_of_untouched hj
      simp only [f, columnWeight, ite_eq_right absent]
  change |tablePayoff (columnActions parts.1 parts.2) y (leftPayoff a (.original i)) -
    a.expected i columns (columnWeight parts.1 ε y)| ≤ _
  rw [original_rowPayoff, sourceEq, add_sub_add_right_eq_sub]
  have bound (j : Nat) (hj : j ∈ parts.1) : |rowCopyValue a y i j - copied j| ≤ 16 * ε := by
    apply rowCopyValue_error _ eq nonnegative alternative hj
    have inside := (mem_selected.mp hj).1
    have member : a.entry i j ∈ (List.range columns).map (a.entry i) := List.mem_map.mpr ⟨j, List.mem_range.mpr inside, rfl⟩
    rcases shape.1 i hi with unit | small
    · exact (unit.1 _ member).elim Or.inl (fun one => Or.inr (Or.inl one))
    · exact small.1 _ member
  have plus : (parts.1.map (rowCopyValue a y i)).sum ≤ (parts.1.map copied).sum + (parts.1.length : Rat) * (16 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
    exact List.sum_le_sum fun j hj => by
      dsimp [Function.const]
      linarith only [(abs_le.mp (bound j hj)).2]
  have minus : (parts.1.map copied).sum ≤ (parts.1.map (rowCopyValue a y i)).sum + (parts.1.length : Rat) * (16 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
    exact List.sum_le_sum fun j hj => by
      dsimp [Function.const]
      linarith only [(abs_le.mp (bound j hj)).1]
  exact abs_le.mpr ⟨by linarith only [minus], by linarith only [plus]⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
