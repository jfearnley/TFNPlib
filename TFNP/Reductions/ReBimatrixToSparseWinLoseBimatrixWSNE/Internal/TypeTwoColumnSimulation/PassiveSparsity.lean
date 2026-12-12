import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ActiveSparsity
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoSlices
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.MatrixShapes

/-! # Preservation of passive payoff slices in a type-two simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open BimatrixStageThree (CoveredMatrix MatrixReady)
open ReBimatrix (nonzeroCount SmallPayoff)
open TypeOneColumnSimulation (SameNonzero nonzeroPayoffs sameNonzero_of_filtered_eq nonzeroPayoffs_perm partition_perm)

private theorem flatMap_at_column {α : Type} {selected : List Nat} {j : Nat} (f : Nat → List α)
    (unique : selected.Nodup) (member : j ∈ selected) (other : ∀ k ≠ j, f k = []) :
    selected.flatMap f = f j := by
  induction selected with
  | nil => simp at member
  | cons k rest ih =>
      have ⟨absent, tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp member with rfl | later
      · rw [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr
          (fun i hi => other i (fun eq => absent (eq ▸ hi))), List.append_nil]
      · rw [List.flatMap_cons, other k (fun eq => absent (eq.symm ▸ later)), List.nil_append, ih tail later]

private theorem passive_original_row (b : PayoffMatrix) (selected : List Nat) (rows j : Nat) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff b (.original j))) =
      nonzeroPayoffs ((List.range rows).map (b.entry j)) := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    rightPayoff, List.map_map, Function.comp_def, Rational.zero]

private theorem passive_trigger_row (b : PayoffMatrix) (selected : List Nat) (rows j : Nat) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff b (.trigger j))) =
      nonzeroPayoffs ((List.range rows).map (b.entry j)) := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    rightPayoff, List.map_map, Function.comp_def, Rational.zero]

private theorem passive_copy_row (b : PayoffMatrix) (selected : List Nat) (rows : Nat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff b (.copy j slot))) = [Rational.one] := by
  simp only [rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_column _ unique member (fun k different => by simp [rightPayoff, Ne.symm different, Rational.zero])]
  cases slot <;> simp [List.map_map, Function.comp_def, rightPayoff, Slot.next, Rational.zero, Rational.one]

private theorem passive_original_column (b : PayoffMatrix) (selected untouched : List Nat) (i : Nat) :
    nonzeroPayoffs ((columnActions selected untouched).map (fun c => rightPayoff b c (.original i))) =
      nonzeroPayoffs ((selected ++ untouched).map (fun j => b.entry j i)) := by
  simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap, List.map_map, Function.comp_def, rightPayoff]
  congr 1
  rw [List.map_eq_flatMap (l := selected), List.filter_flatMap]
  apply List.flatMap_congr
  intro j _
  simp [Rational.zero]

private theorem passive_gadget_column (b : PayoffMatrix) (selected untouched : List Nat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (slot : Slot) :
    nonzeroPayoffs ((columnActions selected untouched).map (fun c => rightPayoff b c (.gadget j slot))) =
      [Rational.one] := by
  simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_column _ unique member (fun k different => by simp [rightPayoff, different, Rational.zero])]
  cases slot <;> simp [List.map_map, Function.comp_def, rightPayoff, Slot.next, Rational.zero, Rational.one]

/-- The same passive slice proof applies before and after a player's own
matrix has been simulated. -/
private theorem passive_slices {a b : PayoffMatrix} {rows columns : Nat} (valid : b.valid columns rows = true)
    (P Q : List Rational → Prop) (rowOne : P [Rational.one]) (colOne : Q [Rational.one])
    (rowTransport : ∀ {xs ys}, SameNonzero xs ys → (∀ q ∈ ys, q.valid = true) → P xs → P ys)
    (colTransport : ∀ {xs ys}, SameNonzero xs ys → (∀ q ∈ ys, q.valid = true) → Q xs → Q ys)
    (rowShape : ∀ j < columns, P ((List.range rows).map (b.entry j)))
    (colShape : ∀ i < rows, Q ((List.range columns).map fun j => b.entry j i)) :
    let parts := columnPartition columns a
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    let m : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
    (∀ j < cs.length, P ((List.range rs.length).map (m.entry j))) ∧
      ∀ i < rs.length, Q ((List.range cs.length).map fun j => m.entry j i) := by
  dsimp only
  let parts := columnPartition columns a
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have unique : parts.1.Nodup := by
    simp only [parts, List.partition_eq_filter_filter]
    exact List.nodup_range.filter _
  constructor
  · intro j hj
    rw [table_row cs rs _ j hj]
    generalize h : cs[j] = c
    have mem : c ∈ cs := h ▸ List.getElem_mem hj
    have member := (columnAction_mem_iff _ _ _).mp mem
    have good : ∀ q ∈ rs.map (rightPayoff b c), q.valid = true := by
      intro q hq
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      exact rightPayoff_valid b columns rows valid c r
    cases c with
    | copy j slot =>
        exact rowTransport (sameNonzero_of_filtered_eq (passive_copy_row b parts.1 rows unique member slot)
          (by decide)) good rowOne
    | trigger j =>
        exact rowTransport (by rw [SameNonzero, passive_trigger_row b parts.1 rows j]) good
          (rowShape j (mem_selected.mp member).1)
    | original j =>
        exact rowTransport (by rw [SameNonzero, passive_original_row b parts.1 rows j]) good
          (rowShape j (mem_untouched.mp member).1)
  · intro i hi
    rw [table_column cs rs _ i hi]
    generalize h : rs[i] = r
    have mem : r ∈ rs := h ▸ List.getElem_mem hi
    have member := (rowAction_mem_iff _ _ _).mp mem
    have good : ∀ q ∈ cs.map (fun c => rightPayoff b c r), q.valid = true := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
      exact rightPayoff_valid b columns rows valid c r
    cases r with
    | gadget j slot =>
        exact colTransport (sameNonzero_of_filtered_eq (passive_gadget_column b parts.1 parts.2 unique member slot)
          (by decide)) good colOne
    | original i =>
        have same : SameNonzero ((List.range columns).map (fun j => b.entry j i))
            (cs.map (fun c => rightPayoff b c (.original i))) := by
          rw [SameNonzero, passive_original_column b parts.1 parts.2 i]
          exact (nonzeroPayoffs_perm ((partition_perm (List.range columns) (selectedColumn a)).map
            (fun j => b.entry j i))).symm
        exact colTransport same good (colShape i member)

theorem passive_sparse {a b : PayoffMatrix} {rows columns : Nat}
    (valid : b.valid columns rows = true) (shape : SparseMatrix columns rows b) :
    let parts := columnPartition columns a
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    SparseMatrix cs.length rs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  have one : SparseLine [Rational.one] := ⟨by simp [ZeroOrOne], by decide⟩
  exact passive_slices valid SparseLine SparseLine one one SparseLine.transport SparseLine.transport shape.1 shape.2

private theorem stageThree_row_transport {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageThree.RowShape xs) : BimatrixStageThree.RowShape ys := by
  rcases shape with ⟨low, count⟩ | ⟨medium, twos, count⟩
  · exact .inl (SparseLine.transport same valid ⟨low, count⟩)
  · exact .inr ⟨same.all valid (.inl rfl) medium, same.valueCount two (by decide) ▸ twos,
      same.nonzeroCount ▸ count⟩

theorem passive_coverage {a b : PayoffMatrix} {rows columns : Nat}
    (covered : ∀ i < rows, ∃ j < columns, 1 ≤ (b.entry j i).toRat) :
    let parts := columnPartition columns a
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    ∀ r ∈ rs, ∃ c ∈ cs, 1 ≤ (rightPayoff b c r).toRat := by
  dsimp only
  let parts := columnPartition columns a
  intro r hr
  have member := (rowAction_mem_iff parts.1 rows r).mp hr
  cases r with
  | gadget j slot => exact ⟨.copy j slot.next, (columnAction_mem_iff _ _ _).mpr member, by simp [rightPayoff]⟩
  | original i =>
      obtain ⟨j, hj, pay⟩ := covered i member
      cases h : selectedColumn a j
      · exact ⟨.original j, (columnAction_mem_iff _ _ _).mpr (mem_untouched.mpr ⟨hj, h⟩), pay⟩
      · exact ⟨.trigger j, (columnAction_mem_iff _ _ _).mpr (mem_selected.mpr ⟨hj, h⟩), pay⟩

theorem passive_stageThree {a b : PayoffMatrix} {rows columns : Nat}
    (valid : b.valid columns rows = true) (shape : CoveredMatrix columns rows b)
    (ready : MatrixReady columns rows b) :
    let parts := columnPartition columns a
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    let m : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
    CoveredMatrix cs.length rs.length m ∧ MatrixReady cs.length rs.length m := by
  dsimp only
  have one : BimatrixStageThree.RowShape [Rational.one] := .inl ⟨by simp [ZeroOrOne], by decide⟩
  have colOne : BimatrixStageTwo.ColumnShape [Rational.one] ∧ BimatrixStageThree.ColumnReady [Rational.one] :=
    ⟨⟨by simp [SmallPayoff], by decide, by decide⟩, .inr (by decide)⟩
  have ⟨row, column⟩ := passive_slices (a := a) valid BimatrixStageThree.RowShape
    (fun line => BimatrixStageTwo.ColumnShape line ∧ BimatrixStageThree.ColumnReady line) one colOne
    stageThree_row_transport
    (fun same good h => ⟨same.stageTwoColumn good h.1, columnReady_of_sameNonzero same h.2⟩)
    shape.1 (fun i hi => ⟨shape.2.1 i hi, ready i hi⟩)
  exact ⟨⟨row, fun i hi => (column i hi).1, DualColumnSimulation.table_covered _ _ _ (passive_coverage (a := a) shape.2.2)⟩,
    fun i hi => (column i hi).2⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
