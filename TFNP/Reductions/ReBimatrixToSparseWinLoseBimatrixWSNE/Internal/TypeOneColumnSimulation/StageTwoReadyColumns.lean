import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ColumnShape
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoConstruction

/-! # Columns without a two are already 3-sparse after the level-four passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two)
open BimatrixStageThree (ColumnReady MatrixReady)
open TypeTwoColumnSimulation (columnReady_of_sameNonzero)

theorem active_stageTwo_ready (rows columns : List Unit) (a : PayoffMatrix)
    (size : rows.length = columns.length) (valid : a.valid rows.length columns.length = true)
    (shape : BimatrixStageOne.CoveredMatrix columns.length a) :
    let parts := (List.range columns.length).partition (selectedColumn .four a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    MatrixReady rs.length cs.length (rs.map fun i => cs.map (leftPayoff .four a i)) := by
  dsimp only
  let parts := (List.range columns.length).partition (selectedColumn .four a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have hs : parts.1.Nodup := by
    simp only [parts, List.partition_eq_filter_filter]
    exact List.nodup_range.filter _
  have length : a.length = columns.length := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1).trans size
  intro j hj
  rw [table_column rs cs _ j hj]
  generalize hc : cs[j] = label
  have labelMem : label ∈ cs := hc ▸ List.getElem_mem hj
  have member := (columnAction_mem_iff parts.1 parts.2 label).mp labelMem
  change ColumnReady (rs.map (fun i => leftPayoff .four a i label))
  cases label with
  | first j =>
      have h := active_encoded_column .four a parts.1 rows false hs member
      apply columnReady_of_sameNonzero (sameNonzero_of_filtered_eq h (filter_cons_nonzero two (by decide) _))
      exact .inl (List.mem_cons_self ..)
  | second j =>
      have h := active_encoded_column .four a parts.1 rows true hs member
      rw [size] at h
      obtain ⟨allowed, unique, count⟩ := selectedFour_source length shape.1 member
      have old := (stageTwo_selected_slices _ allowed unique count).2
      simp only [List.map_map, Function.comp_def] at old
      simp only [ite_true, old] at h
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq h (by decide)) (.inl (by simp))
  | trigger j =>
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq
        (active_trigger_column .four a parts.1 rows hs member) (by decide)) (.inr (by decide))
  | original j =>
      have same : SameNonzero ((List.range columns.length).map fun i => a.entry i j)
          (rs.map fun i => leftPayoff .four a i (.original j)) := by
        unfold SameNonzero
        rw [active_untouched_column, size]
      exact columnReady_of_sameNonzero same (.inr (unselectedFour_source length shape.1 member).2.2)

theorem passive_ready (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (ready : MatrixReady columns.length rows.length b) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    MatrixReady cs.length rs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  dsimp only
  let parts := (List.range columns.length).partition (selectedColumn level a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have hs : parts.1.Nodup := by
    simp only [parts, List.partition_eq_filter_filter]
    exact List.nodup_range.filter _
  intro j hj
  rw [table_column cs rs _ j hj]
  generalize hr : rs[j] = label
  have labelMem : label ∈ rs := hr ▸ List.getElem_mem hj
  have member := (rowAction_mem_iff parts.1 rows label).mp labelMem
  change ColumnReady (cs.map (fun i => rightPayoff b i label))
  cases label with
  | gadget j bit =>
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq
        (passive_gadget_column b parts.1 parts.2 bit hs member) (by decide)) (.inr (by decide))
  | original i =>
      have perm := nonzeroPayoffs_perm ((partition_perm (List.range columns.length) (selectedColumn level a)).map
        (fun j => b.entry j i))
      have h := passive_original_column b parts.1 parts.2 i
      have same : SameNonzero ((List.range columns.length).map fun j => b.entry j i)
          (cs.map fun j => rightPayoff b j (.original i)) := by
        rw [SameNonzero, h]
        exact perm.symm
      exact columnReady_of_sameNonzero same (ready i member)


set_option maxHeartbeats 2000000 in
/-- The two level-four passes leave every column with either a two or
at most three nonzero entries. -/
theorem stageTwoGame_ready {accuracy : Nat → Rat} (x : BimatrixStageOne.Instance accuracy) :
    let g := stageTwoGame x.val.game
    ∀ e ∈ g.edges, MatrixReady (g.actionCount 0) (g.actionCount 1) e.leftPayoff ∧
      MatrixReady (g.actionCount 1) (g.actionCount 0) e.rightPayoff := by
  dsimp only
  obtain ⟨rows, columns, a, b, eq, size, _, _, validA, validB, shapeA, shapeB⟩ := stageOne_components x
  intro e
  rw [eq]
  let parts := (List.range columns.length).partition (selectedColumn .four a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff .four a i)
  let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have square : columns'.length = rows'.length := by rw [rowCount, colCount, square_actions .four rows columns a size]
  have ready : MatrixReady rows'.length columns'.length a' := by
    simpa only [rowCount, colCount] using active_stageTwo_ready rows columns a size validA shapeA
  have valid : b'.valid columns'.length rows'.length = true := by
    simpa only [rowCount, colCount] using table_valid cs rs _ (rightPayoff_valid b _ _ validB)
  have shape : BimatrixStageOne.CoveredMatrix rows'.length b' := by
    rw [← square, colCount]
    exact passive_stageOne .four rows columns a b size validB shapeB
  have active := active_stageTwo_ready columns' rows' b' square valid shape
  have passive := passive_ready .four columns' rows' b' a' ready
  let second := (List.range rows'.length).partition (selectedColumn .four b')
  let hs := rowActions second.1 columns'
  let ks := columnActions second.1 second.2
  let left := ks.map fun j => hs.map (rightPayoff a' j)
  let right := hs.map fun i => ks.map (leftPayoff .four b' i)
  intro member
  change e ∈ [⟨0, 1, left, right⟩] at member
  obtain rfl := List.mem_singleton.mp member
  change MatrixReady (ks.map fun _ => ()).length (hs.map fun _ => ()).length left ∧
    MatrixReady (hs.map fun _ => ()).length (ks.map fun _ => ()).length right
  simpa only [List.length_map] using And.intro passive active

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
