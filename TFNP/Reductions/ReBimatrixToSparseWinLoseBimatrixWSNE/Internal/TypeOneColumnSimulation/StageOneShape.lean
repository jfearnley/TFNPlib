import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.ShapeTransport
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.InputConditions

/-!
# Matrix invariants of the level-eight simulation

The active matrix meets the stage-one restrictions. Each passive row and
column either retains its original nonzero payoffs or is a new singleton
unit payoff. Both outputs preserve column coverage.

## References

Batziou, Fearnley, Ghosh and Savani, Lemmas 5–6 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS1).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four ZeroOrOne ColumnCovered)

theorem table_slices {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (square : rs.length = cs.length) (R C : List Rational → Prop)
    (row : ∀ r ∈ rs, R (cs.map (f r))) (col : ∀ c ∈ cs, C (rs.map (fun r => f r c))) :
    let m : PayoffMatrix := rs.map (fun r => cs.map (f r))
    (∀ i < rs.length, R ((List.range rs.length).map (m.entry i))) ∧
      ∀ j < rs.length, C ((List.range rs.length).map (fun i => m.entry i j)) := by
  dsimp only
  constructor
  · intro i hi
    rw [square, table_row _ _ _ _ hi]
    exact row _ (List.getElem_mem hi)
  · intro j hj
    have hj' : j < cs.length := square ▸ hj
    rw [table_column _ _ _ _ hj']
    exact col _ (List.getElem_mem hj')

theorem table_covered {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (square : rs.length = cs.length)
    (covered : ∀ c ∈ cs, ∃ r ∈ rs, 1 ≤ (f r c).toRat) :
    ColumnCovered rs.length (rs.map fun r => cs.map (f r)) := by
  intro j hj
  have hj' : j < cs.length := square ▸ hj
  obtain ⟨r, hr, payoff⟩ := covered _ (List.getElem_mem hj')
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hr
  refine ⟨i, hi, ?_⟩
  rw [table_entry rs cs f i j hi hj', eq]
  exact payoff

theorem square_actions (level : Level) (rows columns : List Unit) (active : PayoffMatrix)
    (size : rows.length = columns.length) :
    let parts := (List.range columns.length).partition (selectedColumn level active)
    (rowActions parts.1 rows).length = (columnActions parts.1 parts.2).length := by
  dsimp only
  have h := partition_length (List.range columns.length) (selectedColumn level active)
  rw [List.length_range] at h
  rw [rowActions_length, columnActions_length]
  omega

private theorem allowed_untouched {a : PayoffMatrix} {n i j : Nat} (length : a.length = n)
    (shape : ReBimatrix.MatrixShape n a) (hi : i < n)
    (hj : j ∈ ((List.range n).partition (selectedColumn .eight a)).2) :
    ZeroOrOne (a.entry i j) :=
  untouchedColumn_zeroOrOne a j (length.symm ▸ shape.2 j (partition_untouched.mp hj).1)
    (partition_untouched.mp hj).2 i (length.symm ▸ hi)

private theorem selected_column_shape {a : PayoffMatrix} {n j : Nat} (length : a.length = n)
    (shape : ReBimatrix.MatrixShape n a)
    (hj : j ∈ ((List.range n).partition (selectedColumn .eight a)).1) :
    let xs := (List.range n).map fun i => a.entry i j
    BimatrixStageOne.ColumnShape (two :: nonzeroPayoffs (xs.map (encodingPart .eight false))) ∧
      BimatrixStageOne.ColumnShape (Rational.one :: nonzeroPayoffs (xs.map (encodingPart .eight true))) := by
  obtain ⟨inside, picked⟩ := partition_selected.mp hj
  rcases shape.2 j inside with ⟨low, _, _⟩ | ⟨high, unique, count⟩
  · obtain ⟨i, hi, value⟩ := (selectedColumn_iff .eight a j).mp picked
    have member : ReBimatrix.eight ∈ (List.range n).map (fun r => a.entry r j) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (length ▸ hi), value⟩
    exact ((by unfold ZeroOrOne; decide : ¬ ZeroOrOne ReBimatrix.eight) (low _ member)).elim
  · exact first_encoded_columns_shape _ high unique count

private theorem unselected_column_shape {a : PayoffMatrix} {n j : Nat} (length : a.length = n)
    (shape : ReBimatrix.MatrixShape n a)
    (hj : j ∈ ((List.range n).partition (selectedColumn .eight a)).2) :
    BimatrixStageOne.ColumnShape ((List.range n).map fun i => a.entry i j) := by
  let xs := (List.range n).map fun i => a.entry i j
  have values (q : Rational) (hq : q ∈ xs) : ZeroOrOne q := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact allowed_untouched length shape (List.mem_range.mp hi) hj
  have twos : xs.countP (· == two) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q hq
    rcases values q hq with rfl | rfl <;> decide
  have count : ReBimatrix.nonzeroCount xs ≤ 3 := by
    rcases shape.2 j (partition_untouched.mp hj).1 with ⟨_, _, bound⟩ | ⟨_, _, bound⟩
    · exact bound.trans (by decide)
    · exact bound
  exact Or.inl ⟨fun q hq => (values q hq).elim Or.inl (fun h => Or.inr (Or.inl h)), twos ▸ by decide, count⟩

theorem stageOne_gadget_row (bit : Bool) :
    BimatrixStageOne.RowShape [if bit then Rational.one else two, Rational.one] := by
  cases bit
  · exact Or.inr (Or.inl ⟨by simp [ReBimatrix.SmallPayoff, two], by decide, by decide⟩)
  · exact Or.inl ⟨by simp [ZeroOrOne], by decide⟩

private theorem stageOne_trigger_column : BimatrixStageOne.ColumnShape [Rational.one, Rational.one] :=
  Or.inl ⟨by simp [ReBimatrix.SmallPayoff], by decide, by decide⟩

theorem filter_cons_nonzero (v : Rational) (positive : v.numerator ≠ 0) (xs : List Rational) :
    nonzeroPayoffs (v :: nonzeroPayoffs xs) = v :: nonzeroPayoffs xs := by
  have p : (v.numerator != 0) = true := bne_iff_ne.mpr positive
  change List.filter _ (v :: nonzeroPayoffs xs) = _
  rw [List.filter_cons_of_pos (p := fun q : Rational => q.numerator != 0) p]
  exact congrArg (v :: ·) (nonzeroPayoffs_idem xs)

/-- The level-eight active matrix satisfies the stage-one shape and
every column has a response worth at least one. -/
theorem active_stageOne (rows columns : List Unit) (a : PayoffMatrix)
    (size : rows.length = columns.length) (valid : a.valid rows.length columns.length = true)
    (shape : ReBimatrix.MatrixShape columns.length a) :
    let parts := (List.range columns.length).partition (selectedColumn .eight a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    BimatrixStageOne.CoveredMatrix rs.length (rs.map fun i => cs.map (leftPayoff .eight a i)) := by
  let parts := (List.range columns.length).partition (selectedColumn .eight a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have square : rs.length = cs.length := square_actions .eight rows columns a size
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have length : a.length = columns.length := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1).trans size
  have entry := leftPayoff_valid .eight a _ _ valid
  have row (i : RowAction) (hi : i ∈ rs) : BimatrixStageOne.RowShape (cs.map (leftPayoff .eight a i)) := by
    have member := (rowAction_mem_iff parts.1 rows i).mp hi
    have good (q : Rational) (hq : q ∈ cs.map (leftPayoff .eight a i)) : q.valid = true := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact entry i j
    cases i with
    | gadget j bit =>
      exact (sameNonzero_of_filtered_eq (active_gadget_row .eight a parts.1 parts.2 bit hs member)
        (by cases bit <;> decide)).stageOneRow good (stageOne_gadget_row bit)
    | original i =>
      have hi' : i < columns.length := size ▸ member
      have perm := (partition_perm (List.range columns.length) (selectedColumn .eight a)).map (a.entry i)
      have same : SameNonzero ((List.range columns.length).map (a.entry i))
          ((parts.1 ++ parts.2).map (a.entry i)) := nonzeroPayoffs_perm perm.symm
      have prior := same.reRow (by
        intro q hq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
        exact entry_valid a _ _ valid i j) (shape.1 i hi')
      have first := active_original_row_shape a parts.1 parts.2 i prior
        (fun _ hj => allowed_untouched length shape hi' hj)
      exact (sameNonzero_of_filtered_eq rfl (nonzeroPayoffs_idem _)).stageOneRow good first
  have col (j : ColumnAction) (hj : j ∈ cs) :
      BimatrixStageOne.ColumnShape (rs.map (fun i => leftPayoff .eight a i j)) := by
    have member := (columnAction_mem_iff parts.1 parts.2 j).mp hj
    have good (q : Rational) (hq : q ∈ rs.map (fun i => leftPayoff .eight a i j)) : q.valid = true := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact entry i j
    cases j with
    | first j =>
      have h := active_encoded_column .eight a parts.1 rows false hs member
      rw [size] at h
      have old := (selected_column_shape length shape member).1
      simp only [List.map_map, Function.comp_def] at old
      exact (sameNonzero_of_filtered_eq h (filter_cons_nonzero two (by decide) _)).stageOneColumn good old
    | second j =>
      have h := active_encoded_column .eight a parts.1 rows true hs member
      rw [size] at h
      have old := (selected_column_shape length shape member).2
      simp only [List.map_map, Function.comp_def] at old
      exact (sameNonzero_of_filtered_eq h (filter_cons_nonzero Rational.one (by decide) _)).stageOneColumn good old
    | trigger j =>
      exact (sameNonzero_of_filtered_eq (active_trigger_column .eight a parts.1 rows hs member)
        (by decide)).stageOneColumn good stageOne_trigger_column
    | original j =>
      have h := active_untouched_column .eight a parts.1 rows j
      have same : SameNonzero ((List.range columns.length).map fun i => a.entry i j)
          (rs.map fun i => leftPayoff .eight a i (.original j)) := by
        unfold SameNonzero
        rw [h, size]
      exact same.stageOneColumn good (unselected_column_shape length shape member)
  exact ⟨table_slices rs cs _ square _ _ row col, table_covered rs cs _ square
    (left_coverage (level := .eight) (a := a) (fun _ hj => reBimatrix_coverage shape hj) rows size)⟩

theorem passive_shapes (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (valid : b.valid columns.length rows.length = true)
    (R C : List Rational → Prop) (rowOne : R [Rational.one]) (colOne : C [Rational.one])
    (rowTransfer : ∀ {xs ys}, SameNonzero xs ys → (∀ q ∈ ys, q.valid = true) → R xs → R ys)
    (colTransfer : ∀ {xs ys}, SameNonzero xs ys → (∀ q ∈ ys, q.valid = true) → C xs → C ys)
    (row : ∀ i < columns.length, R ((List.range columns.length).map (b.entry i)))
    (col : ∀ j < columns.length, C ((List.range columns.length).map fun i => b.entry i j)) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    let m : PayoffMatrix := cs.map (fun j => rs.map (rightPayoff b j))
    (∀ i < cs.length, R ((List.range cs.length).map (m.entry i))) ∧
      ∀ j < cs.length, C ((List.range cs.length).map (fun i => m.entry i j)) := by
  let parts := (List.range columns.length).partition (selectedColumn level a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have square : rs.length = cs.length := square_actions level rows columns a size
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have entry := rightPayoff_valid b _ _ valid
  have passiveRow (j : ColumnAction) (hj : j ∈ cs) : R (rs.map (rightPayoff b j)) := by
    have member := (columnAction_mem_iff parts.1 parts.2 j).mp hj
    have good (q : Rational) (hq : q ∈ rs.map (rightPayoff b j)) : q.valid = true := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact entry j i
    cases j with
    | first j =>
      exact rowTransfer (sameNonzero_of_filtered_eq (passive_gadget_row b parts.1 rows hs member).1 (by decide))
        good rowOne
    | second j =>
      exact rowTransfer (sameNonzero_of_filtered_eq (passive_gadget_row b parts.1 rows hs member).2 (by decide))
        good rowOne
    | trigger j =>
      have same := (passive_original_row b parts.1 rows j).2
      rw [size] at same
      exact rowTransfer ((List.Perm.of_eq same).symm) good (row j (partition_selected.mp member).1)
    | original j =>
      have same := (passive_original_row b parts.1 rows j).1
      rw [size] at same
      exact rowTransfer ((List.Perm.of_eq same).symm) good (row j (partition_untouched.mp member).1)
  have passiveCol (i : RowAction) (hi : i ∈ rs) : C (cs.map (fun j => rightPayoff b j i)) := by
    have member := (rowAction_mem_iff parts.1 rows i).mp hi
    have good (q : Rational) (hq : q ∈ cs.map (fun j => rightPayoff b j i)) : q.valid = true := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact entry j i
    cases i with
    | gadget j bit =>
      exact colTransfer
        (sameNonzero_of_filtered_eq (passive_gadget_column b parts.1 parts.2 bit hs member) (by decide))
        good colOne
    | original i =>
      have perm := (partition_perm (List.range columns.length) (selectedColumn level a)).map
        (fun j => b.entry j i)
      have same := (nonzeroPayoffs_perm perm.symm).trans
        (List.Perm.of_eq (passive_original_column b parts.1 parts.2 i).symm)
      exact colTransfer same good (col i (size ▸ member))
  exact table_slices cs rs _ square.symm R C passiveRow passiveCol

/-- The passive matrix of a type-one simulation preserves the initial
restricted payoff shape. -/
theorem passive_reBimatrix (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (valid : b.valid columns.length rows.length = true)
    (shape : ReBimatrix.MatrixShape columns.length b) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    ReBimatrix.MatrixShape cs.length (cs.map fun j => rs.map (rightPayoff b j)) :=
  passive_shapes level rows columns a b size valid _ _
    (Or.inl ⟨by simp [ReBimatrix.SmallPayoff], by decide⟩)
    (Or.inl ⟨by simp, by decide, by decide⟩)
    SameNonzero.reRow SameNonzero.reColumn shape.1 shape.2

/-- A passive stage-one matrix keeps its shape and coverage when the
other player is simulated. -/
theorem passive_stageOne (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (valid : b.valid columns.length rows.length = true)
    (shape : BimatrixStageOne.CoveredMatrix columns.length b) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    BimatrixStageOne.CoveredMatrix cs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  refine ⟨passive_shapes level rows columns a b size valid _ _ ?_ ?_
    SameNonzero.stageOneRow SameNonzero.stageOneColumn shape.1.1 shape.1.2, ?_⟩
  · exact Or.inl ⟨by simp [ZeroOrOne], by decide⟩
  · exact Or.inl ⟨by simp [ReBimatrix.SmallPayoff], by decide, by decide⟩
  · exact table_covered _ _ _ (square_actions level rows columns a size).symm
      (right_coverage (level := level) (a := a) shape.2 rows size)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
