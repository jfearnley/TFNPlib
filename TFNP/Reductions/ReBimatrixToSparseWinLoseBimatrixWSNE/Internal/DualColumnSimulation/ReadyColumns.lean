import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ActiveSlices
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeConstruction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ColumnShape

/-! # Preservation of type-two column readiness through a dual pass -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (SameNonzero sameNonzero_of_filtered_eq)
open BimatrixStageThree (ColumnReady MatrixReady)
open TypeTwoColumnSimulation (columnReady_of_sameNonzero)

variable {rows columns : Nat} {a b : PayoffMatrix}

theorem active_ready (shape : StageTwoMatrix rows columns a) (ready : MatrixReady rows columns a) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    MatrixReady rs.length cs.length (rs.map fun i => cs.map (leftPayoff a i)) := by
  dsimp only
  let rs := rowsFor rows columns a
  let cs := columnsFor rows columns a
  intro j hj
  rw [table_column rs cs _ j hj]
  generalize hc : cs[j] = c
  have hc' : c ∈ cs := hc ▸ List.getElem_mem hj
  have mem := (columnAction_mem_iff _ _ _).mp hc'
  cases c with
  | sum i =>
      obtain ⟨p, hp, rfl⟩ := mem
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq (active_sum_column hp) (by decide)) (.inl (by simp))
  | part p side =>
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq (active_part_column shape mem side) (by decide)) (.inr (by decide))
  | trigger p side =>
      exact columnReady_of_sameNonzero (sameNonzero_of_filtered_eq (active_trigger_column mem side) (by decide)) (.inr (by decide))
  | original i =>
      exact columnReady_of_sameNonzero (ys := rs.map fun r => leftPayoff a r (.original i))
        (by rw [SameNonzero, active_untouched_column]) (ready i (mem_untouchedColumns.mp mem).1)

theorem passive_ready (shape : StageTwoMatrix rows columns a) (ready : MatrixReady columns rows b) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    MatrixReady cs.length rs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  dsimp only
  let rs := rowsFor rows columns a
  let cs := columnsFor rows columns a
  intro i hi
  rw [table_column cs rs _ i hi]
  generalize hr : rs[i] = r
  have hr' : r ∈ rs := hr ▸ List.getElem_mem hi
  have mem := (rowAction_mem_iff _ _ _).mp hr'
  cases r with
  | gadget i side second =>
      obtain ⟨p, hp, rfl⟩ := mem
      exact columnReady_of_sameNonzero
        (sameNonzero_of_filtered_eq (passive_gadget_column hp b side second) (by decide)) (.inr (by decide))
  | original i => exact columnReady_of_sameNonzero (passive_original_column shape.column b i).symm (ready i mem)


/-- Readiness is preserved in both owner-first matrices after both passes. -/
theorem stageThreeGame_ready {accuracy : Nat → Rat} (x : BimatrixStageTwo.Instance accuracy)
    (ready : ∀ e ∈ x.val.game.edges,
      MatrixReady (x.val.game.actionCount 0) (x.val.game.actionCount 1) e.leftPayoff ∧
        MatrixReady (x.val.game.actionCount 1) (x.val.game.actionCount 0) e.rightPayoff) :
    let g := stageThreeGame x.val.game
    ∀ e ∈ g.edges, MatrixReady (g.actionCount 0) (g.actionCount 1) e.leftPayoff ∧
      MatrixReady (g.actionCount 1) (g.actionCount 0) e.rightPayoff := by
  dsimp only
  obtain ⟨rows, columns, a, b, eq, _, _, _, va, vb, ha, hb⟩ := stageTwo_components x
  rw [eq] at ready ⊢
  obtain ⟨readyA, readyB⟩ := ready ⟨0, 1, a, b⟩ (by simp)
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor rows.length columns.length a
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' := rs.map fun i => cs.map (leftPayoff a i)
  let b' := cs.map fun j => rs.map (rightPayoff b j)
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have readyA' : MatrixReady rows'.length columns'.length a' := by
    simpa only [rowCount, colCount] using active_ready ha readyA
  have readyB' : MatrixReady columns'.length rows'.length b' := by
    simpa only [rowCount, colCount] using passive_ready ha readyB
  have shapeB' : StageTwoMatrix columns'.length rows'.length b' := by
    simpa only [rowCount, colCount] using (firstPass_shapes rows columns a b ha hb va vb).2.2.2
  have leftReady := passive_ready shapeB' readyA'
  have rightReady := active_ready shapeB' readyB'
  let hs := rowsFor columns'.length rows'.length b'
  let ks := columnsFor columns'.length rows'.length b'
  let left := ks.map fun j => hs.map (rightPayoff a' j)
  let right := hs.map fun i => ks.map (leftPayoff b' i)
  intro e member
  change e ∈ [⟨0, 1, left, right⟩] at member
  obtain rfl := List.mem_singleton.mp member
  change MatrixReady (ks.map fun _ => ()).length (hs.map fun _ => ()).length left ∧
    MatrixReady (hs.map fun _ => ()).length (ks.map fun _ => ()).length right
  simpa only [List.length_map] using And.intro leftReady rightReady

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
