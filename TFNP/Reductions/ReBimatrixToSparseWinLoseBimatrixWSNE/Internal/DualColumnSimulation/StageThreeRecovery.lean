import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeArithmetic
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.RecoveryCorrectness
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneRecovery

/-! # Recovery through the two dual passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix BimatrixRecovery
open TypeOneColumnSimulation (intermediateTolerance intermediateTolerance_value)

def recoverStageThree (ε : Rational) (g : Game) (p : Profile) : Profile :=
  let middle := simulatePlayer false g
  let η := intermediateTolerance ε (maxActions middle)
  recoverPlayer η false g (recoverPlayer ε true middle p)

private theorem recoverColumnPlayer_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs columns.length rows.length b a)
    (shape : StageTwoMatrix columns.length rows.length b)
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ε δ : Rational) (epsDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : 1200 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat < 1)
    (tolerance : 5800 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat ≤ δ.toRat)
    (p : Profile)
    (accepted : checkSupportedProfile ε (simulatePlayer true ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩) p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    checkSupportedProfile δ g (recoverPlayer ε true g p) = true := by
  have transposedValid : (⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ : Game).valid = true := by
    simp [Game.valid, Edge.valid, Game.actionCount, rowPos, colPos, validA, validB]
  have simValid := simulate_valid columns rows b a colPos rowPos validB validA shape.column
  have reversed := swap_checked (swap_valid simValid) ε epsDen p accepted
  change checkSupportedProfile ε (simulate columns rows b a) [p.row 1, p.row 0] = true at reversed
  have recovered := recover_checked source shape.column colPos rowPos validB validA ε δ epsDen δDen nonnegative
    (by simpa only [max_comm columns.length rows.length] using small)
    (by simpa only [max_comm columns.length rows.length] using tolerance) [p.row 1, p.row 0] reversed
  let out := recover ε columns rows b [p.row 1, p.row 0]
  change checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ [out.row 1, out.row 0] = true
  exact swap_checked transposedValid δ δDen out recovered

set_option maxHeartbeats 2000000 in
/-- Unrounded recovery spends at most half of the source tolerance. -/
theorem recoverStageThree_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : StageTwoMatrix rows.length columns.length a) (hb : StageTwoMatrix columns.length rows.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / (2 * (stageThreeCoefficient : Rat) * ((max rows.length columns.length : Nat) : Rat)^9) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageThreeGame g
      checkSupportedProfile (stageThreeTolerance (maxActions target)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageThreeTolerance (maxActions (stageThreeGame g))
    checkSupportedProfile δ g (recoverStageThree ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor rows.length columns.length a
  let rows' := rs.map fun _ => ()
  let columns' := cs.map fun _ => ()
  let a' : PayoffMatrix := rs.map fun i => cs.map (leftPayoff a i)
  let b' : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let middle : Game := ⟨[rows', columns'], [⟨0, 1, a', b'⟩]⟩
  let n := maxActions g
  let m := maxActions middle
  let k := maxActions (stageThreeGame g)
  let ε := stageThreeTolerance k
  let η := intermediateTolerance ε m
  have npos : 0 < n := rowPos.trans_le (le_max_left ..)
  obtain ⟨nm, mk, _, _, _⟩ := stageThreeGame_shape rows columns a b rowPos colPos validA validB ha hb
  have εDen : 0 < ε.denominator := ((Rational.valid_iff _).mp
    (stageThreeTolerance_valid (npos.trans_le (nm.trans mk)))).1
  have ηDen : 0 < η.denominator := Rational.mulRaw_pos εDen (show (0 : Nat) < 1 by decide)
  have ηValue : η.toRat = 17088 * (m : Rat)^2 * ε.toRat := intermediateTolerance_value ε m
  obtain ⟨ε0, η0, smallε, smallη, loss⟩ := stageThreeTolerance_bounds npos nm mk
  have ⟨va, vb, stageThree, stageTwo⟩ := firstPass_shapes rows columns a b ha hb validA validB
  have rowCount : rows'.length = rs.length := List.length_map _
  have colCount : columns'.length = cs.length := List.length_map _
  have active : StageTwoMatrix columns'.length rows'.length b' := by simpa only [rowCount, colCount] using stageTwo
  have passive : BimatrixStageThree.CoveredMatrix rows'.length columns'.length a' := by
    simpa only [rowCount, colCount] using stageThree
  have va' : a'.valid rows'.length columns'.length = true := by simpa only [rowCount, colCount] using va
  have vb' : b'.valid columns'.length rows'.length = true := by simpa only [rowCount, colCount] using vb
  have ⟨growRow, growCol⟩ := simulate_grows rows columns a b ha
  have rowPositive : 0 < rows'.length := rowPos.trans_le growRow
  have colPositive : 0 < columns'.length := colPos.trans_le growCol
  have intermediateBound : 5800 * (m : Rat)^2 * ε.toRat ≤ η.toRat := by
    rw [ηValue]
    gcongr; norm_num
  have back₂ := recoverColumnPlayer_checked (SourcePayoffs.ofStageTwoAndThree active passive) active
    rowPositive colPositive va' vb' ε η εDen ηDen ε0 smallε intermediateBound p accepted
  have sourceBound : 5800 * (n : Rat)^2 * η.toRat ≤ δ.toRat := by
    rw [ηValue]
    exact (show 5800 * (n : Rat)^2 * (17088 * (m : Rat)^2 * ε.toRat) ≤
      17088 * (n : Rat)^2 * (17088 * (m : Rat)^2 * ε.toRat) by gcongr; norm_num).trans (loss.trans δLower)
  exact recover_checked (SourcePayoffs.ofStageTwo ha hb) ha.column rowPos colPos validA validB η δ ηDen δDen
    (ηValue.symm ▸ η0) (ηValue.symm ▸ smallη) sourceBound _ back₂

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
