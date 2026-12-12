import TFNP.Problems.BimatrixWSNE.RoundedWitness
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.TwoPassRecovery

/-! # Rounding the recovered stage-three witness to its encoding budget -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix Polymatrix.GridRounding
open BimatrixStageThree (CoveredMatrix MatrixReady)
open DualColumnSimulation (maxActions entry_bounds_of_columns)

def recoverWinLoseBounded (ε : Rational) (g : Game) (p : Profile) : Profile :=
  roundProfile (winLoseGrid g) (recoverWinLose ε g p)

private theorem winLoseGrid_fits (g : Game) (positive : 0 < maxActions g) :
    4 + 4 * winLoseGrid g ≤ g.profileCutoff := by
  rw [Game.profileCutoff_eq]
  let length := g.encodedSize + 1
  have count : maxActions g ≤ g.encodedSize := max_le (g.actionCount_le_size 0) (g.actionCount_le_size 1)
  have two : 2 ≤ length := by
    have := positive.trans_le count
    omega
  have large : 1 ≤ length^15 := Nat.one_le_pow _ _ (by omega)
  have power : (maxActions g)^15 ≤ length^15 :=
    Nat.pow_le_pow_left (count.trans (Nat.le_succ _)) _
  have spare : 2^25 ≤ length^25 := Nat.pow_le_pow_left two _
  change 4 + 4 * (8 * winLoseCoefficient * (maxActions g)^15) ≤ profileCutoffCoefficient * length^40
  calc
    _ ≤ (4 + 4 * (8 * winLoseCoefficient)) * length^15 := by
      rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ power)
    _ ≤ (profileCutoffCoefficient * 2^25) * length^15 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ (profileCutoffCoefficient * length^25) * length^15 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ spare)
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add]

theorem recoverWinLoseBounded_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : CoveredMatrix rows.length columns.length a) (hb : CoveredMatrix columns.length rows.length b)
    (ra : MatrixReady rows.length columns.length a) (rb : MatrixReady columns.length rows.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / ((winLoseCoefficient : Rat) * ((max rows.length columns.length : Nat) : Rat)^13) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := winLoseGame g
      checkSupportedProfile (winLoseTolerance (maxActions target)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := winLoseTolerance (maxActions (winLoseGame g))
    BimatrixWSNE.check ⟨g, δ⟩ (recoverWinLoseBounded ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let ε := winLoseTolerance (maxActions (winLoseGame g))
  let n := max rows.length columns.length
  let half : Rational := ⟨1, 2 * winLoseCoefficient * n^13⟩
  let grid := winLoseGrid g
  have positive : 0 < n := rowPos.trans_le (le_max_left ..)
  have nPos : (0 : Rat) < n := by exact_mod_cast positive
  have gridEq : grid = 8 * winLoseCoefficient * n^15 := rfl
  have gridPos : 0 < grid := by
    rw [gridEq]
    unfold winLoseCoefficient
    positivity
  have halfDen : 0 < half.denominator := by
    change 0 < 2 * winLoseCoefficient * n^13
    unfold winLoseCoefficient
    positivity
  have halfEq : half.toRat = 1 / (2 * (winLoseCoefficient : Rat) * (n : Rat)^13) := by
    rw [Rational.toRat_eq_div]
    change (1 : Rat) / ((2 * winLoseCoefficient * n^13 : Nat) : Rat) = _
    push_cast
    norm_num
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, colPos, validA, validB]
  have back := recoverWinLose_checked rowPos colPos validA validB ha hb ra rb half halfDen
    (by rw [halfEq]) p accepted
  have roundingError : half.toRat + 2 * (2 * (n : Rat)^2 / grid) ≤ δ.toRat := by
    rw [halfEq, gridEq]
    have identity : 1 / (2 * (winLoseCoefficient : Rat) * (n : Rat)^13) +
        2 * (2 * (n : Rat)^2 / ((8 * winLoseCoefficient * n^15 : Nat) : Rat)) =
        1 / ((winLoseCoefficient : Rat) * (n : Rat)^13) := by
      simp only [winLoseCoefficient, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      field_simp [ne_of_gt nPos]
      ring
    rw [identity]
    exact δLower
  have boundA (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < columns.length) : |(a.entry i j).toRat| ≤ 2 := by
    obtain ⟨sign, upper⟩ := entry_bounds_of_columns ha.2.1 i hi j hj
    rwa [abs_of_nonneg sign]
  have boundB (i : Nat) (hi : i < columns.length) (j : Nat) (hj : j < rows.length) : |(b.entry i j).toRat| ≤ 2 := by
    obtain ⟨sign, upper⟩ := entry_bounds_of_columns hb.2.1 i hi j hj
    rwa [abs_of_nonneg sign]
  exact BimatrixWSNE.roundProfile_check_of_le (le_max_left rows.length columns.length)
    (le_max_right rows.length columns.length) grid gridPos (by norm_num : (0 : Rat) ≤ 2)
    boundA boundB valid (winLoseGrid_fits g positive)
    half δ halfDen δDen roundingError (recoverWinLose ε g p) back

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
