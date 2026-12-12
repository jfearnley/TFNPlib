import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Arithmetic
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.RecoveryCorrectness
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneRecovery

/-! # Recovery through the two type-two passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix BimatrixRecovery
open BimatrixStageThree (CoveredMatrix MatrixReady)
open DualColumnSimulation (maxActions SourcePayoffs table_covered entry_bounds_of_columns)
open TypeOneColumnSimulation (intermediateTolerance intermediateTolerance_value)

private theorem firstPass_passivePayoffs {rows columns : Nat} {a b : PayoffMatrix}
    (source : SourcePayoffs rows columns a b)
    (sparse : SparseMatrix (rowsFor rows columns a).length (columnsFor columns a).length
      ((rowsFor rows columns a).map fun i => (columnsFor columns a).map (leftPayoff a i))) :
    let rs := rowsFor rows columns a
    let cs := columnsFor columns a
    let m : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
    (∀ i < rs.length, ∀ j < cs.length, 0 ≤ (m.entry i j).toRat ∧ (m.entry i j).toRat ≤ 2) ∧
      ∀ j < cs.length, ∃ i < rs.length, 1 ≤ (m.entry i j).toRat := by
  dsimp only
  refine ⟨?_, table_covered _ _ _ (active_coverage source)⟩
  intro i hi j hj
  have units := (sparse.1 i hi).1
  rcases units _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

private theorem sourcePayoffs_of_covered {rows columns : Nat} {a b : PayoffMatrix}
    (ha : CoveredMatrix rows columns a) (hb : CoveredMatrix columns rows b) :
    SourcePayoffs rows columns a b :=
  ⟨entry_bounds_of_columns ha.2.1, entry_bounds_of_columns hb.2.1, ha.2.2, hb.2.2⟩

def recoverWinLose (ε : Rational) (g : Game) (p : Profile) : Profile :=
  let middle := simulatePlayer false g
  let η := intermediateTolerance ε (maxActions middle)
  recoverPlayer η false g (recoverPlayer ε true middle p)

private theorem recoverColumnPlayer_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs columns.length rows.length b a)
    (shape : CoveredMatrix columns.length rows.length b)
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ε δ : Rational) (epsDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : 2048 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat < 1)
    (tolerance : 4224 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat ≤ δ.toRat)
    (p : Profile)
    (accepted : checkSupportedProfile ε (simulatePlayer true ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩) p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    checkSupportedProfile δ g (recoverPlayer ε true g p) = true := by
  have transposedValid : (⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ : Game).valid = true := by
    simp [Game.valid, Edge.valid, Game.actionCount, rowPos, colPos, validA, validB]
  have simValid := simulate_valid columns rows b a colPos rowPos validB validA
  have reversed := swap_checked (swap_valid simValid) ε epsDen p accepted
  change checkSupportedProfile ε (simulate columns rows b a) [p.row 1, p.row 0] = true at reversed
  have recovered := recover_checked source shape colPos rowPos validB validA ε δ epsDen δDen nonnegative
    (by simpa only [max_comm columns.length rows.length] using small)
    (by simpa only [max_comm columns.length rows.length] using tolerance) [p.row 1, p.row 0] reversed
  let out := recover ε columns rows b [p.row 1, p.row 0]
  change checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ [out.row 1, out.row 0] = true
  exact swap_checked transposedValid δ δDen out recovered

set_option maxHeartbeats 2000000 in
/-- Unrounded recovery spends at most half of the source tolerance. -/
theorem recoverWinLose_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : CoveredMatrix rows.length columns.length a) (hb : CoveredMatrix columns.length rows.length b)
    (ra : MatrixReady rows.length columns.length a) (rb : MatrixReady columns.length rows.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / (2 * (winLoseCoefficient : Rat) * ((max rows.length columns.length : Nat) : Rat)^13) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := winLoseGame g
      checkSupportedProfile (winLoseTolerance (maxActions target)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := winLoseTolerance (maxActions (winLoseGame g))
    checkSupportedProfile δ g (recoverWinLose ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor columns.length a
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
  let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let middle : Game := ⟨[rows', columns'], [⟨0, 1, a', b'⟩]⟩
  let n := maxActions g
  let m := maxActions middle
  let k := maxActions (winLoseGame g)
  let ε := winLoseTolerance k
  let η := intermediateTolerance ε m
  have npos : 0 < n := rowPos.trans_le (le_max_left ..)
  obtain ⟨nm, mk, _, _, _⟩ := winLoseGame_shape rows columns a b rowPos colPos validA validB ha hb ra rb
  have εDen : 0 < ε.denominator := ((Rational.valid_iff _).mp
    (winLoseTolerance_valid (npos.trans_le (nm.trans mk)))).1
  have ηDen : 0 < η.denominator := Rational.mulRaw_pos εDen (show (0 : Nat) < 1 by decide)
  have ηValue : η.toRat = 17088 * (m : Rat)^2 * ε.toRat := intermediateTolerance_value ε m
  obtain ⟨ε0, η0, smallε, smallη, loss⟩ := winLoseTolerance_bounds npos nm mk
  have ⟨va, vb, sparse, covered, _⟩ := firstPass_shapes rows columns a b ha hb ra rb validA validB
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have active : CoveredMatrix columns'.length rows'.length b' := by simpa only [rowCount, colCount] using covered
  have original := sourcePayoffs_of_covered ha hb
  have ⟨bounds, coverage⟩ := firstPass_passivePayoffs original sparse
  have passiveBounds : ∀ i < rows'.length, ∀ j < columns'.length, 0 ≤ (a'.entry i j).toRat ∧ (a'.entry i j).toRat ≤ 2 := by
    simpa only [rowCount, colCount] using bounds
  have passiveCoverage : ∀ j < columns'.length, ∃ i < rows'.length, 1 ≤ (a'.entry i j).toRat := by
    simpa only [rowCount, colCount] using coverage
  have va' : a'.valid rows'.length columns'.length = true := by simpa only [rowCount, colCount] using va
  have vb' : b'.valid columns'.length rows'.length = true := by simpa only [rowCount, colCount] using vb
  have ⟨growRow, growCol⟩ := simulate_grows rows columns a b
  have rowPositive : 0 < rows'.length := rowPos.trans_le growRow
  have colPositive : 0 < columns'.length := colPos.trans_le growCol
  have intermediateBound : 4224 * (m : Rat)^2 * ε.toRat ≤ η.toRat := by
    rw [ηValue]
    gcongr; norm_num
  have back₂ := recoverColumnPlayer_checked ⟨entry_bounds_of_columns active.2.1, passiveBounds, active.2.2, passiveCoverage⟩ active
    rowPositive colPositive va' vb' ε η εDen ηDen ε0 smallε intermediateBound p accepted
  have sourceBound : 4224 * (n : Rat)^2 * η.toRat ≤ δ.toRat := by
    rw [ηValue]
    exact (show 4224 * (n : Rat)^2 * (17088 * (m : Rat)^2 * ε.toRat) ≤
      17088 * (n : Rat)^2 * (17088 * (m : Rat)^2 * ε.toRat) by gcongr; norm_num).trans (loss.trans δLower)
  exact recover_checked original ha rowPos colPos validA validB η δ ηDen δDen
    (ηValue.symm ▸ η0) (ηValue.symm ▸ smallη) sourceBound _ back₂

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
