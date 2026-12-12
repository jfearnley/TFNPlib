import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.PassiveStageTwo

/-! # Construction of the covered stage-three game by two dual passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix

def stageThreeGame (g : Game) : Game := simulatePlayer true (simulatePlayer false g)

def maxActions (g : Game) : Nat := max (g.actionCount 0) (g.actionCount 1)

theorem stageTwo_components {accuracy : Nat → Rat} (x : BimatrixStageTwo.Instance accuracy) :
    ∃ (rows columns : List Unit) (a b : PayoffMatrix),
      x.val.game = ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ ∧
        rows.length = columns.length ∧ 0 < rows.length ∧ 0 < columns.length ∧
        a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true ∧
        StageTwoMatrix rows.length columns.length a ∧ StageTwoMatrix columns.length rows.length b := by
  obtain ⟨⟨⟨actions, edges⟩, tolerance⟩, wellFormed⟩ := x
  obtain ⟨two, e, edgesEq, leftEq, rightEq⟩ := wellFormed.1.2.1
  change actions.length = 2 at two
  change edges = [e] at edgesEq
  obtain ⟨rows, columns, rfl⟩ := List.length_eq_two.mp two
  subst edges
  obtain ⟨left, right, a, b⟩ := e
  change left = 0 at leftEq
  change right = 1 at rightEq
  subst left
  subst right
  have validity : 0 < rows.length ∧ 0 < columns.length ∧
      a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true := by
    simpa [Game.valid, Edge.valid, Game.actionCount, and_assoc] using wellFormed.1.1
  have size : rows.length = columns.length := wellFormed.2.1
  have shapes := wellFormed.2.2 ⟨0, 1, a, b⟩ (by simp)
  have count : (⟨⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, tolerance⟩ : BimatrixNash.Data).actionCount =
      columns.length := by
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  rw [count] at shapes
  refine ⟨rows, columns, a, b, rfl, size, validity.1, validity.2.1, validity.2.2.1, validity.2.2.2, ?_, ?_⟩
  · rw [size]
    exact StageTwoMatrix.ofSquare shapes.1
  · rw [size]
    exact StageTwoMatrix.ofSquare shapes.2

/-- A dual pass never reduces either action count. -/
theorem simulate_grows (rows columns : List Unit) (a b : PayoffMatrix)
    (shape : StageTwoMatrix rows.length columns.length a) :
    rows.length ≤ (simulate rows columns a b).actionCount 0 ∧
      columns.length ≤ (simulate rows columns a b).actionCount 1 := by
  obtain ⟨r, c⟩ := simulate_actionCount rows columns a b shape.column
  rw [r, c]
  omega

theorem firstPass_shapes (rows columns : List Unit) (a b : PayoffMatrix)
    (ha : StageTwoMatrix rows.length columns.length a) (hb : StageTwoMatrix columns.length rows.length b)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true) :
    let rs := rowsFor rows.length columns.length a
    let cs := columnsFor rows.length columns.length a
    let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
    let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
    a'.valid rs.length cs.length = true ∧ b'.valid cs.length rs.length = true ∧
      BimatrixStageThree.CoveredMatrix rs.length cs.length a' ∧ StageTwoMatrix cs.length rs.length b' := by
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor rows.length columns.length a
  exact ⟨TypeOneColumnSimulation.table_valid rs cs _ (leftPayoff_valid a _ _ validA),
    TypeOneColumnSimulation.table_valid cs rs _ (rightPayoff_valid b _ _ validB),
    active_stageThree ha (SourcePayoffs.ofStageTwo ha hb) validA, passive_stageTwo ha hb validB⟩

set_option maxHeartbeats 2500000 in
/-- The two passes give a legal rectangular stage-three game, without
reducing the larger action count at either pass. -/
theorem stageThreeGame_shape (rows columns : List Unit) (a b : PayoffMatrix)
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : StageTwoMatrix rows.length columns.length a) (hb : StageTwoMatrix columns.length rows.length b) :
    let original : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let middle := simulatePlayer false original
    let target := stageThreeGame original
    maxActions original ≤ maxActions middle ∧ maxActions middle ≤ maxActions target ∧
      target.valid = true ∧ BimatrixNash.IsBimatrix target ∧
      ∀ e ∈ target.edges,
        BimatrixStageThree.CoveredMatrix (target.actionCount 0) (target.actionCount 1) e.leftPayoff ∧
          BimatrixStageThree.CoveredMatrix (target.actionCount 1) (target.actionCount 0) e.rightPayoff := by
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor rows.length columns.length a
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
  let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let hs := rowsFor columns'.length rows'.length b'
  let ks := columnsFor columns'.length rows'.length b'
  let left := ks.map fun j => hs.map (rightPayoff a' j)
  let right := hs.map fun i => ks.map (leftPayoff b' i)
  let forward : Game := ⟨[ks.map fun _ => (), hs.map fun _ => ()], [⟨0, 1, left, right⟩]⟩
  let flipped : Game := ⟨[hs.map fun _ => (), ks.map fun _ => ()], [⟨0, 1, right, left⟩]⟩
  obtain ⟨va, vb, stageThree, stageTwo⟩ := firstPass_shapes rows columns a b ha hb validA validB
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have active : StageTwoMatrix columns'.length rows'.length b' := by simpa only [rowCount, colCount] using stageTwo
  have passive : BimatrixStageThree.CoveredMatrix rows'.length columns'.length a' := by
    simpa only [rowCount, colCount] using stageThree
  have va' : a'.valid rows'.length columns'.length = true := by simpa only [rowCount, colCount] using va
  have vb' : b'.valid columns'.length rows'.length = true := by simpa only [rowCount, colCount] using vb
  have src := SourcePayoffs.ofStageTwoAndThree active passive
  have ⟨growRow, growCol⟩ := simulate_grows rows columns a b ha
  change rows.length ≤ rows'.length at growRow
  change columns.length ≤ columns'.length at growCol
  have ⟨growLeft, growRight⟩ := simulate_grows columns' rows' b' a' active
  change columns'.length ≤ (hs.map fun _ => ()).length at growLeft
  change rows'.length ≤ (ks.map fun _ => ()).length at growRight
  have flippedValid : flipped.valid = true :=
    simulate_valid columns' rows' b' a' (colPos.trans_le growCol) (rowPos.trans_le growRow) vb' va' active.column
  have valid : forward.valid = true := BimatrixRecovery.swap_valid flippedValid
  have coveredL := passive_stageThree active src va' passive
  have coveredR := active_stageThree active src vb'
  change max rows.length columns.length ≤ max rows'.length columns'.length ∧
    max rows'.length columns'.length ≤ max (ks.map fun _ => ()).length (hs.map fun _ => ()).length ∧
    forward.valid = true ∧ BimatrixNash.IsBimatrix forward ∧ _
  refine ⟨max_le_max growRow growCol, max_le_max growRight growLeft, valid, ⟨rfl, ⟨0, 1, left, right⟩, rfl, rfl, rfl⟩, ?_⟩
  intro e he
  change e ∈ [⟨0, 1, left, right⟩] at he
  obtain rfl := List.mem_singleton.mp he
  change BimatrixStageThree.CoveredMatrix (ks.map fun _ => ()).length (hs.map fun _ => ()).length left ∧
    BimatrixStageThree.CoveredMatrix (hs.map fun _ => ()).length (ks.map fun _ => ()).length right
  simpa only [List.length_map] using And.intro coveredL coveredR

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
