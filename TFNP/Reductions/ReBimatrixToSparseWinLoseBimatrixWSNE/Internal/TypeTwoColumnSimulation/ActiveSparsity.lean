import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.EncodingCounts
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ColumnShape

/-! # The active type-two payoff matrix is 3-sparse and win–lose -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open BimatrixStageThree (CoveredMatrix MatrixReady)
open ReBimatrix (nonzeroCount SmallPayoff)
open TypeOneColumnSimulation (SameNonzero partition_perm nonzeroPayoffs_perm)

def SparseLine (xs : List Rational) : Prop :=
  (∀ q ∈ xs, ZeroOrOne q) ∧ nonzeroCount xs ≤ 3

def SparseMatrix (rows columns : Nat) (m : PayoffMatrix) : Prop :=
  (∀ i < rows, SparseLine ((List.range columns).map (m.entry i))) ∧
    (∀ j < columns, SparseLine ((List.range rows).map fun i => m.entry i j))

abbrev columnPartition (columns : Nat) (a : PayoffMatrix) :=
  (List.range columns).partition (selectedColumn a)

theorem mem_selected {columns : Nat} {a : PayoffMatrix} {j : Nat} :
    j ∈ (columnPartition columns a).1 ↔ j < columns ∧ selectedColumn a j = true := by
  simp [columnPartition, List.partition_eq_filter_filter]

theorem mem_untouched {columns : Nat} {a : PayoffMatrix} {j : Nat} :
    j ∈ (columnPartition columns a).2 ↔ j < columns ∧ selectedColumn a j = false := by
  simp [columnPartition, List.partition_eq_filter_filter, Function.comp_def]

theorem SparseLine.transport {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : SparseLine xs) : SparseLine ys :=
  ⟨same.all valid (.inl rfl) shape.1, same.nonzeroCount ▸ shape.2⟩

theorem encoded_unit (a : PayoffMatrix) (i j : Nat) (slot : Slot) : ZeroOrOne (encodingPart a i j slot) := by
  simp only [encodingPart]
  repeat' (first | exact Or.inl rfl | exact Or.inr rfl | split)

private theorem encoding_block_count {a : PayoffMatrix} {i j : Nat} (valid : SmallPayoff (a.entry i j)) :
    nonzeroCount ([.copy j .first, .copy j .second, .copy j .third, .trigger j].map (leftPayoff a (.original i))) =
      nonzeroCount [a.entry i j] + [a.entry i j].countP (· == two) := by
  rcases valid with zero | one | large
  · simp [nonzeroCount, leftPayoff, encodingPart, zero, Rational.zero, Rational.one, two]
  · cases h : hasTwoOnes (a.take i) j <;>
      simp [nonzeroCount, leftPayoff, encodingPart, one, h, Rational.zero, Rational.one, two]
  · simp [nonzeroCount, leftPayoff, encodingPart, large, Rational.zero, Rational.one, two]

private theorem untouched_unit {a : PayoffMatrix} {rows columns i j : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (hi : i < rows) (hj : j ∈ (columnPartition columns a).2) :
    ZeroOrOne (a.entry i j) := by
  obtain ⟨inside, untouched⟩ := mem_untouched.mp hj
  rcases (shape.2.1 j inside).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) with zero | one | large
  · exact .inl zero
  · exact .inr one
  · have bad := (selectedColumn_iff a j).mpr ⟨i, length.symm ▸ hi, large⟩
    rw [untouched] at bad
    contradiction

private theorem untouched_sparse {a : PayoffMatrix} {rows columns j : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (ready : MatrixReady rows columns a)
    (hj : j ∈ (columnPartition columns a).2) :
    SparseLine ((List.range rows).map fun i => a.entry i j) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact untouched_unit length shape (List.mem_range.mp hi) hj
  · rcases ready j (mem_untouched.mp hj).1 with contains | count
    · obtain ⟨i, hi, value⟩ := List.mem_map.mp contains
      have bad := (selectedColumn_iff a j).mpr ⟨i, length.symm ▸ List.mem_range.mp hi, value⟩
      rw [(mem_untouched.mp hj).2] at bad
      contradiction
    · exact count

private theorem original_row_count {a : PayoffMatrix} {rows columns i : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (hi : i < rows) :
    let parts := columnPartition columns a
    let old := (List.range columns).map (a.entry i)
    nonzeroCount ((columnActions parts.1 parts.2).map (leftPayoff a (.original i))) =
      nonzeroCount old + old.countP (· == two) := by
  dsimp only
  let parts := columnPartition columns a
  have unit (j : Nat) (hj : j ∈ parts.2) : ZeroOrOne (a.entry i j) := untouched_unit length shape hi hj
  have added (j : Nat) (hj : j ∈ parts.1) : SmallPayoff (a.entry i j) :=
    (shape.2.1 j (mem_selected.mp hj).1).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have perm := (partition_perm (List.range columns) (selectedColumn a)).map (a.entry i)
  change _ = nonzeroCount ((List.range columns).map (a.entry i)) + _
  have eqNonzero := perm.countP_congr (p := fun q => q.numerator != 0) (p' := fun q => q.numerator != 0) (fun _ _ => rfl)
  have eqTwos := perm.countP_congr (p := (· == two)) (p' := (· == two)) (fun _ _ => rfl)
  simp only [List.map_append, List.countP_append] at eqNonzero eqTwos
  unfold nonzeroCount
  rw [← eqNonzero, ← eqTwos]
  have absent : (parts.2.map (a.entry i)).countP (· == two) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rcases unit j hj with h | h
    · rw [h]; decide
    · rw [h]; decide
  change _ = (parts.1.map _).countP _ + (parts.2.map _).countP _ + ((parts.1.map _).countP _ + (parts.2.map _).countP _)
  rw [absent, add_zero, add_right_comm]
  change ((columnActions parts.1 parts.2).map (leftPayoff a (.original i))).countP _ = _
  simp only [columnActions, List.map_append, List.countP_append, List.map_flatMap, List.countP_flatMap,
    List.map_map, Function.comp_def]
  have singleton : parts.1.flatMap (fun j => [a.entry i j]) = parts.1.map (a.entry i) := by
    exact List.map_eq_flatMap.symm
  rw [← singleton]
  simp only [List.countP_flatMap, Function.comp_def, ← List.sum_map_add]
  congr 1
  apply congrArg List.sum
  exact List.map_congr_left fun j hj => encoding_block_count (added j hj)


private theorem active_unit {a : PayoffMatrix} {rows columns : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (r : RowAction) (c : ColumnAction)
    (hr : r ∈ rowActions (columnPartition columns a).1 rows)
    (hc : c ∈ columnActions (columnPartition columns a).1 (columnPartition columns a).2) :
    ZeroOrOne (leftPayoff a r c) := by
  cases r <;> cases c <;> simp only [leftPayoff]
  all_goals first
    | exact .inl rfl
    | exact encoded_unit _ _ _ _
    | exact untouched_unit length shape ((rowAction_mem_iff _ _ _).mp hr) ((columnAction_mem_iff _ _ _).mp hc)
    | (split <;> first | exact Or.inl rfl | exact Or.inr rfl)

private theorem original_row_sparse_count {a : PayoffMatrix} {rows columns i : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (hi : i < rows) :
    nonzeroCount ((columnActions (columnPartition columns a).1 (columnPartition columns a).2).map
      (leftPayoff a (.original i))) ≤ 3 := by
  rw [original_row_count length shape hi]
  rcases shape.1 i hi with ⟨values, count⟩ | ⟨_, twos, count⟩
  · have zero : ((List.range columns).map (a.entry i)).countP (· == two) = 0 := by
      apply List.countP_eq_zero.mpr
      intro q hq
      rcases values q hq with rfl | rfl <;> decide
    omega
  · omega

private theorem gadget_row_count (a : PayoffMatrix) (selected untouched : List Nat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    nonzeroCount ((columnActions selected untouched).map (leftPayoff a (.gadget j slot))) = 2 := by
  unfold nonzeroCount columnActions
  simp only [List.map_append, List.countP_append, List.map_flatMap, List.countP_flatMap,
    List.map_map, Function.comp_def, leftPayoff, List.countP_map]
  rw [List.sum_map_eq_nsmul_single j]
  · rw [List.count_eq_one_of_mem unique member, one_nsmul]
    cases slot <;> simp [Rational.zero, Rational.one]
  · intro k different _
    simp [Ne.symm different, Rational.zero]

private theorem copy_column_count (a : PayoffMatrix) (selected : List Nat) (rows : Nat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    nonzeroCount ((rowActions selected rows).map (fun i => leftPayoff a i (.copy j slot))) =
      1 + nonzeroCount ((List.range rows).map fun i => encodingPart a i j slot) := by
  unfold nonzeroCount rowActions
  simp only [List.map_append, List.countP_append, List.map_flatMap, List.countP_flatMap,
    List.map_map, Function.comp_def, leftPayoff]
  rw [List.sum_map_eq_nsmul_single j]
  · rw [List.count_eq_one_of_mem unique member, one_nsmul]
    cases slot <;> simp [Rational.zero, Rational.one]
  · intro k different _
    simp [different, Rational.zero]

private theorem trigger_column_count (a : PayoffMatrix) (selected : List Nat) (rows : Nat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) :
    nonzeroCount ((rowActions selected rows).map (fun i => leftPayoff a i (.trigger j))) = 3 := by
  unfold nonzeroCount rowActions
  simp only [List.map_append, List.countP_append, List.map_flatMap, List.countP_flatMap,
    List.map_map, Function.comp_def, leftPayoff, List.countP_map]
  rw [List.sum_map_eq_nsmul_single j]
  · rw [List.count_eq_one_of_mem unique member, one_nsmul]
    simp [Rational.zero, Rational.one]
  · intro k different _
    simp [different, Rational.zero]

private theorem untouched_column_count (a : PayoffMatrix) (selected : List Nat) (rows j : Nat) :
    nonzeroCount ((rowActions selected rows).map (fun i => leftPayoff a i (.original j))) =
      nonzeroCount ((List.range rows).map fun i => a.entry i j) := by
  simp [nonzeroCount, rowActions, List.map_flatMap, List.countP_flatMap, List.countP_map,
    List.map_map, Function.comp_def, leftPayoff, Rational.zero]

theorem active_sparse {a : PayoffMatrix} {rows columns : Nat} (length : a.length = rows)
    (shape : CoveredMatrix rows columns a) (ready : MatrixReady rows columns a) :
    let parts := columnPartition columns a
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    SparseMatrix rs.length cs.length (rs.map fun i => cs.map (leftPayoff a i)) := by
  dsimp only
  let parts := columnPartition columns a
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have unique : parts.1.Nodup := by
    simp only [parts, List.partition_eq_filter_filter]
    exact List.nodup_range.filter _
  constructor
  · intro i hi
    rw [table_row rs cs _ i hi]
    generalize h : rs[i] = r
    have hr : r ∈ rs := h ▸ List.getElem_mem hi
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      exact active_unit length shape r c hr hc
    · cases r with
      | gadget j slot => rw [gadget_row_count a parts.1 parts.2 unique ((rowAction_mem_iff _ _ _).mp hr) slot]; decide
      | original i => exact original_row_sparse_count length shape ((rowAction_mem_iff _ _ _).mp hr)
  · intro j hj
    rw [table_column rs cs _ j hj]
    generalize h : cs[j] = c
    have hc : c ∈ cs := h ▸ List.getElem_mem hj
    have member := (columnAction_mem_iff _ _ _).mp hc
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact active_unit length shape r c hr hc
    · cases c with
      | copy j slot =>
          rw [copy_column_count a parts.1 rows unique member slot]
          have bounds := encoding_nonzeroCount_le_two length (shape.2.1 j (mem_selected.mp member).1)
            (mem_selected.mp member).2 slot
          omega
      | trigger j => rw [trigger_column_count a parts.1 rows unique member]
      | original j =>
          rw [untouched_column_count a parts.1 rows j]
          exact (untouched_sparse length shape ready member).2

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
