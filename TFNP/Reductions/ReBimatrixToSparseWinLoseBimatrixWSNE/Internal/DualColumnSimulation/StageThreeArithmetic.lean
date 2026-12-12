import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeConstruction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassTolerance

/-! # Size-indexed tolerance and rounding grid for the dual passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (twoPassTolerance twoPassTolerance_valid twoPassTolerance_bounds)

def stageThreeCoefficient : Nat := 384 * 17088^4

def stageThreeTolerance (actions : Nat) : Rational :=
  twoPassTolerance stageThreeCoefficient 9 actions

def stageThreeAccuracy (actions : Nat) : Rat := (stageThreeTolerance actions).toRat

def stageThreeData (g : Game) : BimatrixNash.Data := ⟨g, stageThreeTolerance (maxActions g)⟩

def stageThreeGrid (g : Game) : Nat := 3072 * 17088^4 * (g.actionCount 0)^11

theorem stageThreeTolerance_valid {n : Nat} (positive : 0 < n) : (stageThreeTolerance n).valid = true :=
  twoPassTolerance_valid (by decide : 0 < stageThreeCoefficient) positive

theorem stageThreeTolerance_value (n : Nat) :
    (stageThreeTolerance n).toRat = 1 / (768 * 17088^6 * (n : Rat)^13) := by
  rw [Rational.toRat_eq_div]
  change (1 : Rat) / ((2 * (384 * 17088^4) * 17088^2 * n^13 : Nat) : Rat) = _
  push_cast
  congr 1
  ring

/-- The common two-pass budget reserves half the source tolerance for
rounding. Its per-pass inflation exceeds the loss of the dual gadget,
and its intermediate tolerances meet the dual mass bounds. -/
theorem stageThreeTolerance_bounds {n m k : Nat} (npos : 0 < n) (nm : n ≤ m) (mk : m ≤ k) :
    let ε := (stageThreeTolerance k).toRat
    let η := 17088 * (m : Rat)^2 * ε
    0 ≤ ε ∧ 0 ≤ η ∧ 1200 * (m : Rat)^2 * ε < 1 ∧ 1200 * (n : Rat)^2 * η < 1 ∧
      17088 * (n : Rat)^2 * η ≤ 1 / (2 * (stageThreeCoefficient : Rat) * (n : Rat)^9) := by
  dsimp only
  let ε := (stageThreeTolerance k).toRat
  let η := 17088 * (m : Rat)^2 * ε
  obtain ⟨ε0, η0, _, _, final⟩ := twoPassTolerance_bounds (coefficient := stageThreeCoefficient) 9
    (by decide) npos nm mk
  change 0 ≤ ε at ε0
  change 0 ≤ η at η0
  change 17088 * (n : Rat)^2 * η ≤ _ at final
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast npos
  have powOne : 1 ≤ (n : Rat)^9 := one_le_pow₀ nOne
  have coefOne : (1 : Rat) ≤ (stageThreeCoefficient : Rat) := by decide
  have half : (1 : Rat) / (2 * (stageThreeCoefficient : Rat) * (n : Rat)^9) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right coefOne (show 0 ≤ (n : Rat)^9 by positivity)]
  have finalSmall := final.trans_lt half
  have scale : (1 : Rat) ≤ 17088 * (n : Rat)^2 := by nlinarith
  have expansion : η ≤ 17088 * (n : Rat)^2 * η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right scale η0
  have ηSmall : η < 1 := expansion.trans_lt finalSmall
  refine ⟨ε0, η0, ?_, ?_, final⟩
  · exact lt_of_le_of_lt (show 1200 * (m : Rat)^2 * ε ≤ η by
      change _ ≤ 17088 * (m : Rat)^2 * ε
      gcongr; norm_num) ηSmall
  · exact lt_of_le_of_lt (show 1200 * (n : Rat)^2 * η ≤ 17088 * (n : Rat)^2 * η by
      gcongr; norm_num) finalSmall

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
