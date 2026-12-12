import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeArithmetic
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.TwoPassConstruction

/-! # Tolerance budget for the two type-two passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (maxActions)
open TypeOneColumnSimulation (twoPassTolerance twoPassTolerance_valid twoPassTolerance_bounds)

def winLoseCoefficient : Nat := 768 * 17088^6

def winLoseTolerance (actions : Nat) : Rational :=
  twoPassTolerance winLoseCoefficient 13 actions

def winLoseAccuracy (actions : Nat) : Rat := (winLoseTolerance (max 1 actions)).toRat

theorem winLoseAccuracy_of_pos {actions : Nat} (positive : 0 < actions) :
    winLoseAccuracy actions = (winLoseTolerance actions).toRat := by
  rw [winLoseAccuracy, max_eq_right (show 1 ≤ actions from positive)]

def winLoseData (g : Game) : BimatrixNash.Data := ⟨g, winLoseTolerance (maxActions g)⟩

def winLoseGrid (g : Game) : Nat := 8 * winLoseCoefficient * (maxActions g)^15

theorem winLoseTolerance_valid {n : Nat} (positive : 0 < n) : (winLoseTolerance n).valid = true :=
  twoPassTolerance_valid (by decide : 0 < winLoseCoefficient) positive

theorem winLoseAccuracy_pos (actions : Nat) : 0 < winLoseAccuracy actions := by
  have positive : 0 < max 1 actions := Nat.zero_lt_one.trans_le (le_max_left ..)
  have den := ((Rational.valid_iff _).mp (winLoseTolerance_valid positive)).1
  rw [winLoseAccuracy, Rational.toRat_eq_div]
  change 0 < (1 : Rat) / ((winLoseTolerance (max 1 actions)).denominator : Rat)
  exact div_pos (by norm_num) (by exact_mod_cast den)

/-- Half the input tolerance covers the two normalization steps. -/
theorem winLoseTolerance_bounds {n m k : Nat} (npos : 0 < n) (nm : n ≤ m) (mk : m ≤ k) :
    let ε := (winLoseTolerance k).toRat
    let η := 17088 * (m : Rat)^2 * ε
    0 ≤ ε ∧ 0 ≤ η ∧ 2048 * (m : Rat)^2 * ε < 1 ∧ 2048 * (n : Rat)^2 * η < 1 ∧
      17088 * (n : Rat)^2 * η ≤ 1 / (2 * (winLoseCoefficient : Rat) * (n : Rat)^13) := by
  dsimp only
  let ε := (winLoseTolerance k).toRat
  let η := 17088 * (m : Rat)^2 * ε
  obtain ⟨ε0, η0, _, _, final⟩ := twoPassTolerance_bounds (coefficient := winLoseCoefficient) 13
    (by decide) npos nm mk
  change 0 ≤ ε at ε0
  change 0 ≤ η at η0
  change 17088 * (n : Rat)^2 * η ≤ _ at final
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast npos
  have powOne : 1 ≤ (n : Rat)^13 := one_le_pow₀ nOne
  have coefOne : (1 : Rat) ≤ (winLoseCoefficient : Rat) := by decide
  have half : (1 : Rat) / (2 * (winLoseCoefficient : Rat) * (n : Rat)^13) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right coefOne (show 0 ≤ (n : Rat)^13 by positivity)]
  have finalSmall := final.trans_lt half
  have scale : (1 : Rat) ≤ 17088 * (n : Rat)^2 := by nlinarith
  have expansion : η ≤ 17088 * (n : Rat)^2 * η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right scale η0
  have ηSmall := expansion.trans_lt finalSmall
  exact ⟨ε0, η0,
    (show 2048 * (m : Rat)^2 * ε ≤ η by
      change _ ≤ 17088 * (m : Rat)^2 * ε
      gcongr; norm_num).trans_lt ηSmall,
    (show 2048 * (n : Rat)^2 * η ≤ 17088 * (n : Rat)^2 * η by gcongr; norm_num).trans_lt finalSmall,
    final⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
