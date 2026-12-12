import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoSlices

/-!
# Stage-two shape of the simulated active matrix

The level-four simulation produces covered stage-two payoff matrices.
In a row with two twos, each comes from the second copy of a distinct
selected column, so their unique ones are on distinct gadget rows.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount)

theorem table_pairedTwos {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (square : rs.length = cs.length) (rowsDistinct : rs.Nodup) (colsDistinct : cs.Nodup)
    (paired : ∀ i ∈ rs, ∀ j ∈ cs, ∀ k ∈ cs, j ≠ k → f i j = two → f i k = two →
      ∃ r ∈ rs, ∃ s ∈ rs, r ≠ s ∧
        (∀ t ∈ rs, f t j = Rational.one ↔ t = r) ∧
        (∀ t ∈ rs, f t k = Rational.one ↔ t = s)) :
    BimatrixStageTwo.PairedTwos rs.length (rs.map fun r => cs.map (f r)) := by
  intro i hi j hj k hk distinct vj vk
  have hj' : j < cs.length := square ▸ hj
  have hk' : k < cs.length := square ▸ hk
  rw [table_entry _ _ _ _ _ hi hj'] at vj
  rw [table_entry _ _ _ _ _ hi hk'] at vk
  have h : cs[j] ≠ cs[k] := fun eq => distinct (colsDistinct.getElem_inj.mp eq)
  obtain ⟨r, hr, s, hs, different, left, right⟩ := paired _ (List.getElem_mem hi)
    _ (List.getElem_mem hj') _ (List.getElem_mem hk') h vj vk
  obtain ⟨r', hr', rEq⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨s', hs', sEq⟩ := List.mem_iff_getElem.mp hs
  refine ⟨r', hr', s', hs', ?_, ?_, ?_⟩
  · intro eq
    subst s'
    exact different (rEq.symm.trans sEq)
  · intro t ht
    rw [table_entry _ _ _ _ _ ht hj', left _ (List.getElem_mem ht), ← rEq, rowsDistinct.getElem_inj]
  · intro t ht
    rw [table_entry _ _ _ _ _ ht hk', right _ (List.getElem_mem ht), ← sEq, rowsDistinct.getElem_inj]

private theorem gadget_two {a : PayoffMatrix} {j : Nat} {bit : Bool} {c : ColumnAction}
    (payoff : leftPayoff .four a (.gadget j bit) c = two) : c = .first j := by
  cases c <;> cases bit <;> simp [leftPayoff, two, Rational.zero, Rational.one] at payoff ⊢
  all_goals first | exact payoff.symm | (split at payoff <;> cases payoff)

private theorem original_two {a : PayoffMatrix} {n i : Nat}
    (length : a.length = n) (shape : BimatrixStageOne.MatrixShape n a) (hi : i < n)
    {c : ColumnAction} (hc : c ∈ columnActions
      ((List.range n).partition (selectedColumn .four a)).1 ((List.range n).partition (selectedColumn .four a)).2)
    (payoff : leftPayoff .four a (.original i) c = two) :
    (∃ j < n, c = .second j ∧ a.entry i j = four) ∨
      ∃ j < n, c = .original j ∧ a.entry i j = two := by
  let parts := (List.range n).partition (selectedColumn .four a)
  have member := (columnAction_mem_iff parts.1 parts.2 c).mp hc
  cases c with
  | first j =>
    change encodingPart .four false (a.entry i j) = two at payoff
    simp only [encodingPart, Bool.false_eq_true, ite_false] at payoff
    split at payoff <;> exact ((by decide : ¬ _ = two) payoff).elim
  | second j =>
    have h := selectedFour_source length shape member
    have jInside := (partition_selected.mp member).1
    have allowed := h.1 (a.entry i j) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    change encodingPart .four true (a.entry i j) = two at payoff
    rcases allowed with (zero | one) | fourEq
    · rw [zero] at payoff
      exact ((by decide : ¬ encodingPart .four true Rational.zero = two) payoff).elim
    · rw [one] at payoff
      exact ((by decide : ¬ encodingPart .four true Rational.one = two) payoff).elim
    · exact Or.inl ⟨j, jInside, rfl, fourEq⟩
  | trigger j => exact ((by decide : Rational.zero ≠ two) payoff).elim
  | original j => exact Or.inr ⟨j, (partition_untouched.mp member).1, rfl, payoff⟩

private theorem original_pair {a : PayoffMatrix} {n i : Nat} (length : a.length = n)
    (shape : BimatrixStageOne.MatrixShape n a) (hi : i < n)
    {c d : ColumnAction}
    (hc : c ∈ columnActions ((List.range n).partition (selectedColumn .four a)).1
      ((List.range n).partition (selectedColumn .four a)).2)
    (hd : d ∈ columnActions ((List.range n).partition (selectedColumn .four a)).1
      ((List.range n).partition (selectedColumn .four a)).2)
    (different : c ≠ d) (vc : leftPayoff .four a (.original i) c = two)
    (vd : leftPayoff .four a (.original i) d = two) :
    ∃ j k, j ≠ k ∧ c = .second j ∧ d = .second k := by
  let row := (List.range n).map (a.entry i)
  have cSource := original_two length shape hi hc vc
  have dSource := original_two length shape hi hd vd
  have mem (j : Nat) (hj : j < n) : a.entry i j ∈ row :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rcases shape.1 i hi with ⟨low, _⟩ | ⟨medium, count, _⟩ | ⟨high, _⟩
  · rcases cSource with ⟨j, hj, _, value⟩ | ⟨j, hj, _, value⟩
    · have h := low _ (mem j hj)
      rw [value] at h
      exact ((by unfold ZeroOrOne; decide : ¬ZeroOrOne four) h).elim
    · have h := low _ (mem j hj)
      rw [value] at h
      exact ((by unfold ZeroOrOne; decide : ¬ZeroOrOne two) h).elim
  · have fromOriginal (e : ColumnAction)
        (whereTwo : (∃ j < n, e = .second j ∧ a.entry i j = four) ∨
          ∃ j < n, e = .original j ∧ a.entry i j = two) :
        ∃ j < n, e = .original j ∧ a.entry i j = two := by
      rcases whereTwo with ⟨j, hj, _, value⟩ | other
      · have h := medium _ (mem j hj)
        rw [value] at h
        exact ((by unfold SmallPayoff; decide : ¬SmallPayoff four) h).elim
      · exact other
    obtain ⟨j, hj, rfl, vc⟩ := fromOriginal c cSource
    obtain ⟨k, hk, rfl, vd⟩ := fromOriginal d dSource
    let found := (List.range n).filter (fun t => a.entry i t == two)
    have size : found.length = 1 := by
      rw [show found.length = row.countP (· == two) by
        simp only [found, row, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def]]
      exact count
    obtain ⟨same, eq⟩ := List.length_eq_one_iff.mp size
    have location (t : Nat) (ht : t < n) (value : a.entry i t = two) : t = same := by
      have member : t ∈ found := List.mem_filter.mpr ⟨List.mem_range.mpr ht, beq_iff_eq.mpr value⟩
      rw [eq] at member
      exact List.mem_singleton.mp member
    exact (different (congrArg ColumnAction.original ((location j hj vc).trans (location k hk vd).symm))).elim
  · have fromSecond (e : ColumnAction)
        (whereTwo : (∃ j < n, e = .second j ∧ a.entry i j = four) ∨
          ∃ j < n, e = .original j ∧ a.entry i j = two) : ∃ j, e = .second j := by
      rcases whereTwo with ⟨j, _, eq, _⟩ | ⟨j, hj, _, value⟩
      · exact ⟨j, eq⟩
      · have h := high _ (mem j hj)
        rw [value] at h
        exact ((by decide : ¬(two = Rational.zero ∨ two = four)) h).elim
    obtain ⟨j, rfl⟩ := fromSecond c cSource
    obtain ⟨k, rfl⟩ := fromSecond d dSource
    exact ⟨j, k, fun eq => different (congrArg ColumnAction.second eq), rfl, rfl⟩

private theorem second_one {a : PayoffMatrix} {n j : Nat} (length : a.length = n)
    (shape : BimatrixStageOne.MatrixShape n a) (rows : List Unit) (size : rows.length = n)
    (hj : j ∈ ((List.range n).partition (selectedColumn .four a)).1) :
    ∀ r ∈ rowActions ((List.range n).partition (selectedColumn .four a)).1 rows,
      leftPayoff .four a r (.second j) = Rational.one ↔ r = .gadget j true := by
  intro r hr
  let parts := (List.range n).partition (selectedColumn .four a)
  have member := (rowAction_mem_iff parts.1 rows r).mp hr
  cases r with
  | gadget k bit =>
    cases bit <;> by_cases eq : k = j <;> simp [leftPayoff, eq, Rational.one, Rational.zero]
  | original i =>
    have h := selectedFour_source length shape hj
    have allowed := h.1 (a.entry i j) (List.mem_map.mpr ⟨i, List.mem_range.mpr (size ▸ member), rfl⟩)
    change encodingPart .four true (a.entry i j) = Rational.one ↔ _
    rcases allowed with (zero | one) | fourEq <;>
      first | rw [zero] | rw [one] | rw [fourEq]
    all_goals simp [encodingPart, Level.large, Level.half, four, two, Rational.zero, Rational.one]

/-- The active level-four matrix has the stage-two shape and the paired
unit entries required for the dual simulation. -/
theorem active_stageTwo (rows columns : List Unit) (a : PayoffMatrix)
    (size : rows.length = columns.length) (valid : a.valid rows.length columns.length = true)
    (shape : BimatrixStageOne.CoveredMatrix columns.length a) :
    let parts := (List.range columns.length).partition (selectedColumn .four a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    BimatrixStageTwo.CoveredMatrix rs.length (rs.map fun i => cs.map (leftPayoff .four a i)) := by
  let parts := (List.range columns.length).partition (selectedColumn .four a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have square : rs.length = cs.length := square_actions .four rows columns a size
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have hu : parts.2.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have length : a.length = columns.length := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1).trans size
  have entry := leftPayoff_valid .four a _ _ valid
  have row (i : RowAction) (hi : i ∈ rs) : BimatrixStageTwo.RowShape (cs.map (leftPayoff .four a i)) := by
    have member := (rowAction_mem_iff parts.1 rows i).mp hi
    have good (q : Rational) (hq : q ∈ cs.map (leftPayoff .four a i)) : q.valid = true := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact entry i j
    cases i with
    | gadget j bit =>
      have simple : BimatrixStageTwo.RowShape [if bit then Rational.one else two, Rational.one] := by
        cases bit
        · exact Or.inr (Or.inl ⟨by simp [SmallPayoff, two], by decide, by decide⟩)
        · exact Or.inl ⟨by simp [ZeroOrOne], by decide⟩
      exact (sameNonzero_of_filtered_eq (active_gadget_row .four a parts.1 parts.2 bit hs member)
        (by cases bit <;> decide)).stageTwoRow good simple
    | original i =>
      have inside : i < columns.length := size ▸ member
      have perm := (partition_perm (List.range columns.length) (selectedColumn .four a)).map (a.entry i)
      have same : SameNonzero ((List.range columns.length).map (a.entry i))
          ((parts.1 ++ parts.2).map (a.entry i)) := nonzeroPayoffs_perm perm.symm
      have source := same.stageOneRow (by
        intro q hq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
        exact entry_valid a _ _ valid i j) (shape.1.1 i inside)
      exact stageTwo_original_slice a parts.1 parts.2 i source
        (fun j hj => (selectedFour_source length shape.1 hj).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr inside, rfl⟩))
        (fun j hj => (unselectedFour_source length shape.1 hj).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr inside, rfl⟩))
        good
  have col (j : ColumnAction) (hj : j ∈ cs) :
      BimatrixStageTwo.ColumnShape (rs.map (fun i => leftPayoff .four a i j)) := by
    have member := (columnAction_mem_iff parts.1 parts.2 j).mp hj
    have good (q : Rational) (hq : q ∈ rs.map (fun i => leftPayoff .four a i j)) : q.valid = true := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact entry i j
    cases j with
    | first j =>
      have h := active_encoded_column .four a parts.1 rows false hs member
      rw [size] at h
      obtain ⟨allowed, unique, count⟩ := selectedFour_source length shape.1 member
      have old := (stageTwo_selected_slices _ allowed unique count).1
      simp only [List.map_map, Function.comp_def] at old
      exact (sameNonzero_of_filtered_eq h (filter_cons_nonzero two (by decide) _)).stageTwoColumn good old
    | second j =>
      have h := active_encoded_column .four a parts.1 rows true hs member
      rw [size] at h
      obtain ⟨allowed, unique, count⟩ := selectedFour_source length shape.1 member
      have old := (stageTwo_selected_slices _ allowed unique count).2
      simp only [List.map_map, Function.comp_def] at old
      simp only [ite_true, old] at h
      exact (sameNonzero_of_filtered_eq h (by decide)).stageTwoColumn good
        ⟨by simp [SmallPayoff, two], by decide, by decide⟩
    | trigger j =>
      exact (sameNonzero_of_filtered_eq (active_trigger_column .four a parts.1 rows hs member)
        (by decide)).stageTwoColumn good ⟨by simp [SmallPayoff], by decide, by decide⟩
    | original j =>
      have same : SameNonzero ((List.range columns.length).map fun i => a.entry i j)
          (rs.map fun i => leftPayoff .four a i (.original j)) := by
        unfold SameNonzero
        rw [active_untouched_column, size]
      obtain ⟨allowed, unique, count⟩ := unselectedFour_source length shape.1 member
      exact same.stageTwoColumn good ⟨allowed, unique, count.trans (by decide)⟩
  have pairs : BimatrixStageTwo.PairedTwos rs.length (rs.map fun i => cs.map (leftPayoff .four a i)) := by
    apply table_pairedTwos rs cs (leftPayoff .four a) square (rowActions_nodup _ _ hs)
      (columnActions_nodup _ _ hs hu)
    intro i hi j hj k hk different vj vk
    cases i with
    | gadget c bit =>
      exact (different ((gadget_two vj).trans (gadget_two vk).symm)).elim
    | original i =>
      have inside := (rowAction_mem_iff parts.1 rows (.original i)).mp hi
      obtain ⟨j, k, distinct, rfl, rfl⟩ :=
        original_pair length shape.1 (size ▸ inside) hj hk different vj vk
      have jMem := (columnAction_mem_iff parts.1 parts.2 (.second j)).mp hj
      have kMem := (columnAction_mem_iff parts.1 parts.2 (.second k)).mp hk
      exact ⟨.gadget j true, gadgetRow_mem _ _ jMem true, .gadget k true, gadgetRow_mem _ _ kMem true,
        fun eq => distinct (RowAction.gadget.inj eq).1,
        second_one length shape.1 rows size jMem, second_one length shape.1 rows size kMem⟩
  obtain ⟨rowsShape, colsShape⟩ := table_slices rs cs _ square _ _ row col
  exact ⟨rowsShape, colsShape, pairs, table_covered rs cs _ square
    (left_coverage (level := .four) shape.2 rows size)⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
