import TFNP.Data.Polymatrix.RoundedProfileSize
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Budget
import TFNP.Reductions.TypeOneColumnSimulation.StageOneRecovery

/-!
# Bounded witnesses for the two level-eight passes

The composed recovery first uses half the restricted bimatrix tolerance.
A grid with cubically many ticks gives room for the final rounding,
and the rounded witness fits the source verifier's encoding budget.
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix Polymatrix.GridRounding

def stageOneGrid (g : Game) : Nat := 3072 * (g.actionCount 0)^3

def recoverStageOneBounded (ε : Rational) (g : Game) (p : Profile) : Profile :=
  roundProfile (stageOneGrid g) (recoverStageOne ε g p)

private theorem stageOneGrid_fits (g : Game) : 4 + 4 * stageOneGrid g ≤ g.profileCutoff := by
  rw [Game.profileCutoff_eq]
  let length := g.encodedSize + 1
  have one : 1 ≤ length := Nat.succ_le_succ (Nat.zero_le _)
  have big : 1 ≤ length^40 := Nat.one_le_pow _ _ one
  have cube : (g.actionCount 0)^3 ≤ length^40 :=
    (Nat.pow_le_pow_left ((g.actionCount_le_size 0).trans (Nat.le_succ _)) 3).trans
      (Nat.pow_le_pow_right one (by decide))
  calc
    4 + 4 * stageOneGrid g ≤ 4 * length^40 + (4 * 3072) * length^40 := by
      unfold stageOneGrid
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ cube)
    _ = (4 + 4 * 3072) * length^40 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem rePayoff_bound {a : PayoffMatrix} {n i j : Nat} (shape : ReBimatrix.MatrixShape n a)
    (hi : i < n) (hj : j < n) : |(a.entry i j).toRat| ≤ 8 := by
  rcases reBimatrix_entry_values shape hi hj with (zero | one | two) | eight
  · norm_num [zero]
  · norm_num [one]
  · norm_num [two, Rational.toRat_eq_div]
  · norm_num [eight, ReBimatrix.eight, Rational.toRat_eq_div]

/-- The result of two level-eight passes in reverse, including rounding,
satisfies both source verifier checks at the one-quarter coefficient. -/
theorem recoverStageOneBounded_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (positive : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : ReBimatrix.MatrixShape columns.length a) (shapeB : ReBimatrix.MatrixShape columns.length b)
    (δ : Rational) (δDen : 0 < δ.denominator) (δLower : 1 / (96 * (columns.length : Rat)) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageOneGame g
      checkSupportedProfile (stageOneTolerance (target.actionCount 0)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageOneTolerance ((stageOneGame g).actionCount 0)
    SparseWinLoseBimatrixWSNE.check ⟨g, δ⟩ (recoverStageOneBounded ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let ε := stageOneTolerance ((stageOneGame g).actionCount 0)
  let n := columns.length
  let half : Rational := ⟨1, 192 * n⟩
  let grid := stageOneGrid g
  let recovered := recoverStageOne ε g p
  have nPos : (0 : Rat) < n := by exact_mod_cast positive
  have gridEq : grid = 3072 * n^3 := by
    change 3072 * rows.length^3 = 3072 * n^3
    rw [size]
  have gridPos : 0 < grid := by rw [gridEq]; positivity
  have halfDen : 0 < half.denominator := by change 0 < 192 * n; positivity
  have halfEq : half.toRat = 1 / (192 * (n : Rat)) := by
    rw [Rational.toRat_eq_div]
    change (1 : Rat) / ((192 * n : Nat) : Rat) = _
    push_cast
    rfl
  have rowPos : 0 < rows.length := size.symm ▸ positive
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, positive, validA, validB]
  have back := recoverStageOne_checked size positive validA validB shapeA shapeB half halfDen
    (halfEq.symm ▸ le_rfl) p accepted
  have mixed := ((checkSupportedProfile_iff half g recovered valid halfDen).mp back).1
  have roundingError : half.toRat + 2 * (8 * (n : Rat)^2 / grid) ≤ δ.toRat := by
    rw [halfEq, gridEq]
    have h : 1 / (192 * (n : Rat)) + 2 * (8 * (n : Rat)^2 / ((3072 * n^3 : Nat) : Rat)) =
        1 / (96 * (n : Rat)) := by
      push_cast
      field_simp [ne_of_gt nPos]
      ring
    rw [h]
    exact δLower
  have c := roundProfile_checked size grid gridPos (by norm_num : (0 : Rat) ≤ 8)
    (fun _ hi _ hj => rePayoff_bound shapeA (size ▸ hi) hj)
    (fun _ hi _ hj => rePayoff_bound shapeB hi (size ▸ hj))
    valid half δ halfDen δDen roundingError recovered back
  have bound := roundProfile_size_le g grid gridPos (stageOneGrid_fits g) recovered mixed
  have fits : probabilityProfileSize (roundProfile grid recovered) ≤ BimatrixNash.witnessLimit g := by
    rw [BimatrixNash.witnessLimit_eq]
    exact bound.trans (Nat.mul_le_mul_right _
      (by decide : profileCutoffCoefficient + 8 ≤ 2 * profileCutoffCoefficient))
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (fits.trans
    (SparseWinLoseBimatrixWSNE.nashWitnessLimit_le g)), c⟩

end TFNP.TypeOneColumnSimulation
