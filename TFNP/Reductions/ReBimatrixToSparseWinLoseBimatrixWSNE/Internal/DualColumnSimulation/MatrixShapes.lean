import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ActiveSlices
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoSlices

/-! # Stage-three shapes and preservation of passive payoff restrictions -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount)
open TypeOneColumnSimulation (nonzeroPayoffs SameNonzero sameNonzero_of_filtered_eq)

private theorem transportedStageThreeRow {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageThree.RowShape xs) : BimatrixStageThree.RowShape ys := by
  rcases shape with ⟨low, count⟩ | ⟨medium, twos, count⟩
  · exact .inl ⟨same.all valid (Or.inl rfl) low, same.nonzeroCount ▸ count⟩
  · exact .inr ⟨same.all valid (Or.inl rfl) medium, same.valueCount two (by decide) ▸ twos,
      same.nonzeroCount ▸ count⟩

private theorem row_units (n : Nat) (bound : n ≤ 3) :
    BimatrixStageThree.RowShape (List.replicate n Rational.one) := by
  refine .inl ⟨fun q h => .inr (List.mem_replicate.mp h).2, ?_⟩
  simpa [nonzeroCount, List.countP_replicate, Rational.one] using bound

private theorem row_two : BimatrixStageThree.RowShape [two] :=
  .inr ⟨by simp [SmallPayoff, two], by decide, by decide⟩

private theorem col_units (n : Nat) (bound : n ≤ 4) :
    BimatrixStageTwo.ColumnShape (List.replicate n Rational.one) := by
  refine ⟨fun q h => .inr (.inl (List.mem_replicate.mp h).2), ?_, ?_⟩
  · have diff : (Rational.one == two) = false := by decide
    simp [List.countP_replicate, diff]
  · simpa [nonzeroCount, List.countP_replicate, Rational.one] using bound

private theorem col_two : BimatrixStageTwo.ColumnShape [Rational.one, Rational.one, two] :=
  ⟨by simp [SmallPayoff, two], by decide, by decide⟩

theorem table_covered {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (covers : ∀ j ∈ cs, ∃ i ∈ rs, 1 ≤ (f i j).toRat) :
    ∀ j < cs.length, ∃ i < rs.length, 1 ≤ (PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i j).toRat := by
  intro j hj
  obtain ⟨r, hr, pay⟩ := covers cs[j] (List.getElem_mem hj)
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i, hi, ?_⟩
  rw [table_entry _ _ _ _ _ hi hj, eq]
  exact pay

private theorem no_pair_of_at_most_one_two {rows columns : Nat} {a : PayoffMatrix} {i : Nat}
    (count : ((List.range columns).map (a.entry i)).countP (· == two) ≤ 1) :
    ∀ p ∈ pairs rows columns a, p.row ≠ i := by
  intro p hp eq
  obtain ⟨_, hj, hk, distinct, left, right⟩ := pairs_info hp
  let twos := (List.range columns).filter (fun j => a.entry i j == two)
  have size : twos.length ≤ 1 := by
    simpa only [twos, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def] using count
  have hl : p.left ∈ twos := List.mem_filter.mpr ⟨List.mem_range.mpr hj, beq_iff_eq.mpr (eq ▸ left)⟩
  have hr : p.right ∈ twos := List.mem_filter.mpr ⟨List.mem_range.mpr hk, beq_iff_eq.mpr (eq ▸ right)⟩
  have lower := (show [p.left, p.right].Nodup by simp [distinct]).length_le_of_subset (l₂ := twos) (by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hl
    · exact hr)
  simp only [List.length_cons, List.length_nil] at lower
  omega

/-- The active matrix after one pass has covered stage-three shape. -/
theorem active_stageThree {rows columns : Nat} {a b : PayoffMatrix}
    (shape : StageTwoMatrix rows columns a) (source : SourcePayoffs rows columns a b)
    (valid : a.valid rows columns = true) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    BimatrixStageThree.CoveredMatrix rs.length cs.length (rs.map fun i => cs.map (leftPayoff a i)) := by
  dsimp only
  let rs := rowsFor rows columns a
  let cs := columnsFor rows columns a
  have rowValid (r : RowAction) (q : Rational) (hq : q ∈ cs.map (leftPayoff a r)) : q.valid = true := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    exact leftPayoff_valid a rows columns valid r c
  have colValid (c : ColumnAction) (q : Rational) (hq : q ∈ rs.map (fun r => leftPayoff a r c)) : q.valid = true := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact leftPayoff_valid a rows columns valid r c
  refine ⟨?_, ?_, table_covered rs cs _ (active_coverage source)⟩
  · intro i hi
    rw [table_row rs cs _ i hi]
    generalize hr : rs[i] = r
    have mem : r ∈ rs := hr ▸ List.getElem_mem hi
    have member := (rowAction_mem_iff _ _ _).mp mem
    cases r with
    | gadget row side second =>
        obtain ⟨p, hp, rfl⟩ := member
        cases second
        · exact transportedStageThreeRow
            (sameNonzero_of_filtered_eq (active_gadget_row hp side false) (by decide)) (rowValid _) (row_units 2 (by decide))
        · exact transportedStageThreeRow
            (sameNonzero_of_filtered_eq (active_gadget_row hp side true) (by decide)) (rowValid _) (row_units 3 (by decide))
    | original i =>
        rcases shape.row i member with ⟨values, count⟩ | ⟨values, twos, count⟩ | ⟨values, count⟩
        · have noPair (p : Pair) (hp : p ∈ pairs rows columns a) : p.row ≠ i := by
            intro eq
            have ⟨_, hl, _, _, left, _⟩ := pairs_info hp
            have allowed := values _ (List.mem_map.mpr ⟨p.left, List.mem_range.mpr hl, rfl⟩)
            have value : a.entry i p.left = two := eq ▸ left
            rw [value] at allowed
            exact ((by unfold ZeroOrOne; decide : ¬ ZeroOrOne two) allowed).elim
          exact transportedStageThreeRow (active_unpaired_row shape member noPair) (rowValid _) (.inl ⟨values, count⟩)
        · have noPair := no_pair_of_at_most_one_two (rows := rows) (by rw [twos] : _ ≤ 1)
          exact transportedStageThreeRow (active_unpaired_row shape member noPair) (rowValid _)
            (.inr ⟨values, twos, count⟩)
        · exact transportedStageThreeRow
            (sameNonzero_of_filtered_eq (active_paired_row member values count) (by decide)) (rowValid _) row_two
  · intro j hj
    rw [table_column rs cs _ j hj]
    generalize hc : cs[j] = c
    have mem : c ∈ cs := hc ▸ List.getElem_mem hj
    have member := (columnAction_mem_iff _ _ _).mp mem
    cases c with
    | sum row =>
        obtain ⟨p, hp, rfl⟩ := member
        exact SameNonzero.stageTwoColumn
          (sameNonzero_of_filtered_eq (active_sum_column hp) (by decide)) (colValid _) col_two
    | part p side =>
        exact SameNonzero.stageTwoColumn
          (sameNonzero_of_filtered_eq (active_part_column shape member side) (by decide)) (colValid _) (col_units 3 (by decide))
    | trigger p side =>
        exact SameNonzero.stageTwoColumn
          (sameNonzero_of_filtered_eq (active_trigger_column member side) (by decide)) (colValid _) (col_units 2 (by decide))
    | original j =>
        exact SameNonzero.stageTwoColumn
          (xs := (List.range rows).map fun i => a.entry i j)
          (by rw [SameNonzero, active_untouched_column]) (colValid _)
          (shape.column j (mem_untouchedColumns.mp member).1)

/-- Passive rows satisfy any row restriction that allows the new unit
rows and is invariant under permuting entries and inserting zeros. -/
theorem passive_shapes {rows columns : Nat} {a b : PayoffMatrix} (shape : StageTwoMatrix rows columns a)
    (valid : b.valid columns rows = true) (P : List Rational → Prop)
    (transport : ∀ {xs ys}, SameNonzero xs ys → (∀ q ∈ ys, q.valid = true) → P xs → P ys)
    (one : P [Rational.one]) (twoUnits : P [Rational.one, Rational.one])
    (rowShape : ∀ j < columns, P ((List.range rows).map (b.entry j)))
    (colShape : ∀ i < rows, BimatrixStageTwo.ColumnShape ((List.range columns).map fun j => b.entry j i)) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    let table := cs.map fun j => rs.map (rightPayoff b j)
    (∀ j < cs.length, P ((List.range rs.length).map (PayoffMatrix.entry table j))) ∧
      ∀ i < rs.length, BimatrixStageTwo.ColumnShape ((List.range cs.length).map fun j => PayoffMatrix.entry table j i) := by
  dsimp only
  let rs := rowsFor rows columns a
  let cs := columnsFor rows columns a
  have rowValid (c : ColumnAction) (q : Rational) (hq : q ∈ rs.map (rightPayoff b c)) : q.valid = true := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact rightPayoff_valid b columns rows valid c r
  have colValid (r : RowAction) (q : Rational) (hq : q ∈ cs.map (fun c => rightPayoff b c r)) : q.valid = true := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    exact rightPayoff_valid b columns rows valid c r
  constructor
  · intro j hj
    rw [table_row cs rs _ j hj]
    generalize hc : cs[j] = c
    have mem : c ∈ cs := hc ▸ List.getElem_mem hj
    have member := (columnAction_mem_iff _ _ _).mp mem
    cases c with
    | sum row =>
        obtain ⟨p, hp, rfl⟩ := member
        exact transport (sameNonzero_of_filtered_eq (passive_sum_row hp b) (by decide)) (rowValid _) twoUnits
    | part p side => exact transport (sameNonzero_of_filtered_eq (passive_part_row member b side) (by decide)) (rowValid _) one
    | trigger p side =>
        exact transport (by rw [SameNonzero, passive_trigger_row b (pairs rows columns a) rows p side]) (rowValid _)
          (rowShape _ (pair_column_lt member side))
    | original i =>
        exact transport (by rw [SameNonzero, passive_original_row b (pairs rows columns a) rows i]) (rowValid _)
          (rowShape _ (mem_untouchedColumns.mp member).1)
  · intro i hi
    rw [table_column cs rs _ i hi]
    generalize hr : rs[i] = r
    have mem : r ∈ rs := hr ▸ List.getElem_mem hi
    have member := (rowAction_mem_iff _ _ _).mp mem
    cases r with
    | gadget row side second =>
        obtain ⟨p, hp, rfl⟩ := member
        exact SameNonzero.stageTwoColumn (sameNonzero_of_filtered_eq (passive_gadget_column hp b side second) (by decide))
          (colValid _) (col_units 1 (by decide))
    | original i => exact SameNonzero.stageTwoColumn (passive_original_column shape.column b i).symm (colValid _) (colShape _ member)

theorem passive_stageThree {rows columns : Nat} {a b : PayoffMatrix}
    (shape : StageTwoMatrix rows columns a) (source : SourcePayoffs rows columns a b)
    (valid : b.valid columns rows = true) (shapeB : BimatrixStageThree.CoveredMatrix columns rows b) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    BimatrixStageThree.CoveredMatrix cs.length rs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  obtain ⟨r, c⟩ := passive_shapes shape valid BimatrixStageThree.RowShape transportedStageThreeRow
    (row_units 1 (by decide)) (row_units 2 (by decide)) shapeB.1 shapeB.2.1
  exact ⟨r, c, table_covered _ _ _ (passive_coverage source)⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
