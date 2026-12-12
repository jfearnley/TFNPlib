import TFNP.Problems.SparseWinLoseBimatrix
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.PassiveSparsity
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeConstruction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery

/-! # The two type-two passes produce a 3-sparse win–lose bimatrix game -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageThree (CoveredMatrix MatrixReady)
open ReBimatrix (nonzeroCount)
open DualColumnSimulation (maxActions)

def winLoseGame (g : Game) : Game := simulatePlayer true (simulatePlayer false g)

private theorem sparse_table_check {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (sparse : SparseMatrix rs.length cs.length (rs.map fun i => cs.map (f i))) :
    let m := rs.map fun i => cs.map (f i)
    (m.all (fun row => row.all (fun q => q == Rational.zero || q == Rational.one) &&
        decide ((row.filter fun q => q.numerator != 0).length ≤ 3)) &&
      (List.range cs.length).all (fun j =>
        decide ((m.filter fun row => (row[j]?.getD Rational.zero).numerator != 0).length ≤ 3))) = true := by
  dsimp only
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro line mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hr
    have shape := sparse.1 i hi
    rw [table_row rs cs f i hi, eq] at shape
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun q hq => ?_), ?_⟩
    · simpa only [Bool.or_eq_true, beq_iff_eq] using (show q = Rational.zero ∨ q = Rational.one from shape.1 q hq)
    · simpa only [decide_eq_true_eq, ← List.countP_eq_length_filter, nonzeroCount] using shape.2
  · apply List.all_eq_true.mpr
    intro j hj
    have jLt := List.mem_range.mp hj
    have shape := (sparse.2 j jLt).2
    rw [table_column rs cs f j jLt] at shape
    simpa only [decide_eq_true_eq, ← List.countP_eq_length_filter, nonzeroCount, List.countP_map,
      Function.comp_def, List.getElem?_map, List.getElem?_eq_getElem jLt, Option.map_some,
      Option.getD_some] using shape

private theorem sparse_table {α β : Type} (rs : List α) (cs : List β)
    (a : α → β → Rational) (b : β → α → Rational)
    (left : SparseMatrix rs.length cs.length (rs.map fun i => cs.map (a i)))
    (right : SparseMatrix cs.length rs.length (cs.map fun j => rs.map (b j))) :
    SparseWinLoseBimatrix.isSparseWinLose (tableGame rs cs a b) = true := by
  simp only [tableGame, SparseWinLoseBimatrix.isSparseWinLose, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.length_map]
  exact ⟨sparse_table_check rs cs a left, sparse_table_check cs rs b right⟩

theorem simulate_grows (rows columns : List Unit) (a b : PayoffMatrix) :
    rows.length ≤ (simulate rows columns a b).actionCount 0 ∧
      columns.length ≤ (simulate rows columns a b).actionCount 1 := by
  obtain ⟨r, c⟩ := simulate_actionCount rows columns a b
  rw [r, c]
  omega

theorem ready_components {accuracy : Nat → Rat} (x : (BimatrixStageThree.readyProblem accuracy).Instance) :
    ∃ (rows columns : List Unit) (a b : PayoffMatrix),
      (x.val : BimatrixNash.Data).game = ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ ∧
        0 < rows.length ∧ 0 < columns.length ∧ a.valid rows.length columns.length = true ∧
        b.valid columns.length rows.length = true ∧ CoveredMatrix rows.length columns.length a ∧
        CoveredMatrix columns.length rows.length b ∧ MatrixReady rows.length columns.length a ∧
        MatrixReady columns.length rows.length b := by
  obtain ⟨⟨⟨actions, edges⟩, tolerance⟩, wellFormed, ready⟩ := x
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
  have valid : 0 < rows.length ∧ 0 < columns.length ∧
      a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true := by
    simpa [Game.valid, Edge.valid, Game.actionCount, and_assoc] using wellFormed.1.1
  have ⟨ha, hb⟩ := wellFormed.2 ⟨0, 1, a, b⟩ (by simp)
  have ⟨ra, rb⟩ := ready ⟨0, 1, a, b⟩ (by simp)
  exact ⟨rows, columns, a, b, rfl, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, ha, hb, ra, rb⟩

theorem firstPass_shapes (rows columns : List Unit) (a b : PayoffMatrix)
    (ha : CoveredMatrix rows.length columns.length a) (hb : CoveredMatrix columns.length rows.length b)
    (ra : MatrixReady rows.length columns.length a) (rb : MatrixReady columns.length rows.length b)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true) :
    let parts := columnPartition columns.length a
    let rs := rowActions parts.1 rows.length
    let cs := columnActions parts.1 parts.2
    let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
    let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
    a'.valid rs.length cs.length = true ∧ b'.valid cs.length rs.length = true ∧
      SparseMatrix rs.length cs.length a' ∧ CoveredMatrix cs.length rs.length b' ∧ MatrixReady cs.length rs.length b' := by
  dsimp only
  let parts := columnPartition columns.length a
  let rs := rowActions parts.1 rows.length
  let cs := columnActions parts.1 parts.2
  have length : a.length = rows.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp validA).1
  have ⟨passive, ready⟩ := passive_stageThree (a := a) validB hb rb
  exact ⟨TypeOneColumnSimulation.table_valid rs cs _ (leftPayoff_valid a _ _ validA),
    TypeOneColumnSimulation.table_valid cs rs _ (rightPayoff_valid b _ _ validB),
    active_sparse length ha ra, passive, ready⟩

set_option maxHeartbeats 2500000 in
/-- The final game satisfies the same sparse win–lose check used by the
search problems for both approximation notions. -/
theorem winLoseGame_shape (rows columns : List Unit) (a b : PayoffMatrix)
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : CoveredMatrix rows.length columns.length a) (hb : CoveredMatrix columns.length rows.length b)
    (ra : MatrixReady rows.length columns.length a) (rb : MatrixReady columns.length rows.length b) :
    let original : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let middle := simulatePlayer false original
    let target := winLoseGame original
    maxActions original ≤ maxActions middle ∧ maxActions middle ≤ maxActions target ∧
      target.valid = true ∧ BimatrixNash.IsBimatrix target ∧ SparseWinLoseBimatrix.isSparseWinLose target = true := by
  let parts := columnPartition columns.length a
  let rs := rowActions parts.1 rows.length
  let cs := columnActions parts.1 parts.2
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
  let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let parts' := columnPartition rows'.length b'
  let hs := rowActions parts'.1 columns'.length
  let ks := columnActions parts'.1 parts'.2
  let left := ks.map fun j => hs.map (rightPayoff a' j)
  let right := hs.map fun i => ks.map (leftPayoff b' i)
  let forward : Game := tableGame ks hs (rightPayoff a') (leftPayoff b')
  let flipped : Game := tableGame hs ks (leftPayoff b') (rightPayoff a')
  obtain ⟨va, vb, sparseA, shapeB, readyB⟩ := firstPass_shapes rows columns a b ha hb ra rb validA validB
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have active : CoveredMatrix columns'.length rows'.length b' := by simpa only [rowCount, colCount] using shapeB
  have ready : MatrixReady columns'.length rows'.length b' := by simpa only [rowCount, colCount] using readyB
  have passive : SparseMatrix rows'.length columns'.length a' := by simpa only [rowCount, colCount] using sparseA
  have va' : a'.valid rows'.length columns'.length = true := by simpa only [rowCount, colCount] using va
  have vb' : b'.valid columns'.length rows'.length = true := by simpa only [rowCount, colCount] using vb
  have ⟨growRow, growCol⟩ := simulate_grows rows columns a b
  change rows.length ≤ rows'.length at growRow
  change columns.length ≤ columns'.length at growCol
  have ⟨growLeft, growRight⟩ := simulate_grows columns' rows' b' a'
  change columns'.length ≤ (hs.map fun _ => ()).length at growLeft
  change rows'.length ≤ (ks.map fun _ => ()).length at growRight
  have flippedValid : flipped.valid = true :=
    simulate_valid columns' rows' b' a' (colPos.trans_le growCol) (rowPos.trans_le growRow) vb' va'
  have valid : forward.valid = true := BimatrixRecovery.swap_valid flippedValid
  have sparseL : SparseMatrix ks.length hs.length left := passive_sparse va' passive
  have blength : b'.length = columns'.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp vb').1
  have sparseR : SparseMatrix hs.length ks.length right := active_sparse blength active ready
  change max rows.length columns.length ≤ max rows'.length columns'.length ∧
    max rows'.length columns'.length ≤ max (ks.map fun _ => ()).length (hs.map fun _ => ()).length ∧
    forward.valid = true ∧ BimatrixNash.IsBimatrix forward ∧ SparseWinLoseBimatrix.isSparseWinLose forward = true
  exact ⟨max_le_max growRow growCol, max_le_max growRight growLeft, valid, ⟨rfl, ⟨0, 1, left, right⟩, rfl, rfl, rfl⟩,
    sparse_table ks hs (rightPayoff a') (leftPayoff b') sparseL sparseR⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
