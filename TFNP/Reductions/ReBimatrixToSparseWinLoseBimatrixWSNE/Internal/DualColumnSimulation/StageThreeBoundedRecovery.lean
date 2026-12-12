import TFNP.Problems.BimatrixWSNE.RoundedWitness
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeRecovery

/-! # Rounding the recovered stage-two witness to its encoding budget -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix Polymatrix.GridRounding

def recoverStageThreeBounded (ε : Rational) (g : Game) (p : Profile) : Profile :=
  roundProfile (stageThreeGrid g) (recoverStageThree ε g p)

theorem recoverStageThreeBounded_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (positive : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ha : StageTwoMatrix rows.length columns.length a) (hb : StageTwoMatrix columns.length rows.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / ((stageThreeCoefficient : Rat) * (columns.length : Rat)^9) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageThreeGame g
      checkSupportedProfile (stageThreeTolerance (maxActions target)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageThreeTolerance (maxActions (stageThreeGame g))
    BimatrixWSNE.check ⟨g, δ⟩ (recoverStageThreeBounded ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let ε := stageThreeTolerance (maxActions (stageThreeGame g))
  let n := columns.length
  let half : Rational := ⟨1, 2 * stageThreeCoefficient * n^9⟩
  let grid := stageThreeGrid g
  have nPos : (0 : Rat) < n := by exact_mod_cast positive
  have maxEq : max rows.length columns.length = n := by rw [size, max_self]
  have gridEq : grid = 3072 * 17088^4 * n^11 := by
    change 3072 * 17088^4 * rows.length^11 = _
    rw [size]
  have gridPos : 0 < grid := by rw [gridEq]; positivity
  have halfDen : 0 < half.denominator := by
    change 0 < 2 * stageThreeCoefficient * n^9
    unfold stageThreeCoefficient
    positivity
  have halfEq : half.toRat = 1 / (2 * (stageThreeCoefficient : Rat) * (n : Rat)^9) := by
    rw [Rational.toRat_eq_div]
    change (1 : Rat) / ((2 * stageThreeCoefficient * n^9 : Nat) : Rat) = _
    push_cast
    norm_num
  have rowPos : 0 < rows.length := size.symm ▸ positive
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, positive, validA, validB]
  have back := recoverStageThree_checked rowPos positive validA validB ha hb half halfDen
    (by rw [maxEq, halfEq]) p accepted
  have roundingError : half.toRat + 2 * (2 * (n : Rat)^2 / grid) ≤ δ.toRat := by
    rw [halfEq, gridEq]
    have identity : 1 / (2 * (stageThreeCoefficient : Rat) * (n : Rat)^9) +
        2 * (2 * (n : Rat)^2 / ((3072 * 17088^4 * n^11 : Nat) : Rat)) =
        1 / ((stageThreeCoefficient : Rat) * (n : Rat)^9) := by
      simp only [stageThreeCoefficient, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      field_simp [ne_of_gt nPos]
      ring
    rw [identity]
    exact δLower
  have boundA (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < columns.length) : |(a.entry i j).toRat| ≤ 2 := by
    obtain ⟨sign, upper⟩ := entry_bounds_of_columns ha.column i hi j hj
    rwa [abs_of_nonneg sign]
  have boundB (i : Nat) (hi : i < columns.length) (j : Nat) (hj : j < rows.length) : |(b.entry i j).toRat| ≤ 2 := by
    obtain ⟨sign, upper⟩ := entry_bounds_of_columns hb.column i hi j hj
    rwa [abs_of_nonneg sign]
  exact BimatrixWSNE.roundProfile_check size grid gridPos (by norm_num : (0 : Rat) ≤ 2)
    boundA boundB valid (BimatrixWSNE.grid_fits g (3072 * 17088^4) 11 (by decide) (by decide))
    half δ halfDen δDen roundingError (recoverStageThree ε g p) back

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
