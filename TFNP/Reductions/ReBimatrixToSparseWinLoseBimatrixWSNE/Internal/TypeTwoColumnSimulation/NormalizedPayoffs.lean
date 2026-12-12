import TFNP.Data.Polymatrix.PayoffScaling
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.PayoffRecovery

/-! # Well-supported deviations after type-two normalization -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (SourcePayoffs)

theorem normalized_wellSupported {rows columns : List Unit} {a b : PayoffMatrix} {ε : Rat}
    {x : RowAction → Rat} {y : ColumnAction → Rat}
    (source : SourcePayoffs rows.length columns.length a b)
    (valid : a.valid rows.length columns.length = true)
    (shape : BimatrixStageThree.CoveredMatrix rows.length columns.length a)
    (npos : 0 < max rows.length columns.length)
    (eq : Equilibrium rows.length columns.length a b ε x y) (nonnegative : 0 ≤ ε)
    (small : 2048 * ((max rows.length columns.length : Nat) : Rat)^2 * ε < 1)
    (p : Nat → Nat → Rat)
    (leftScale : ∀ i < rows.length, originalRowMass rows.length x * p 0 i = x (.original i))
    (rightScale : let parts := columnPartition columns.length a
      ∀ j < columns.length, retainedColumnMass parts.1 parts.2 y ε * p 1 j = columnWeight parts.1 ε y j) :
    (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).WellSupported
      (4224 * ((max rows.length columns.length : Nat) : Rat)^2 * ε) p := by
  let n : Rat := ((max rows.length columns.length : Nat) : Rat)
  let parts := columnPartition columns.length a
  let rowMass := originalRowMass rows.length x
  let colMass := retainedColumnMass parts.1 parts.2 y ε
  have length : a.length = rows.length := beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1
  have oneN : 1 ≤ n := by dsimp [n]; exact_mod_cast npos
  have nPos : 0 < n := by linarith
  have nSquare : n ≤ n^2 := by nlinarith [mul_le_mul_of_nonneg_left oneN nPos.le]
  have targetSmall : ε < 1 / (4 * n) := by
    apply (lt_div_iff₀ (by positivity : 0 < 4 * n)).mpr
    calc
      ε * (4 * n) = (4 * n) * ε := mul_comm ..
      _ ≤ (2048 * n^2) * ε := mul_le_mul_of_nonneg_right (by linarith) nonnegative
      _ < 1 := small
  obtain ⟨c, hc, large⟩ := (response_floors source npos eq).2
  have alternative : ∃ j ∈ columnsFor columns.length a,
      ε < tablePayoff (rowsFor rows.length columns.length a) x (rightPayoff b j) :=
    ⟨c, hc, targetSmall.trans_le large⟩
  have ⟨rowLower, colLower⟩ := recovery_mass_bounds length source npos eq nonnegative small
  change 1 / (64 * n) ≤ rowMass at rowLower
  change 1 / (128 * n) ≤ colMass at colLower
  have rowPos : 0 < rowMass := lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) nPos)) rowLower
  have colPos : 0 < colMass := lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) nPos)) colLower
  have count : (parts.1.length : Rat) ≤ n := by
    have upper := List.length_filter_le (p := selectedColumn a) (l := List.range columns.length)
    rw [List.length_range] at upper
    have countNat : parts.1.length ≤ max rows.length columns.length := by
      simpa only [parts, List.partition_eq_filter_filter] using upper.trans (le_max_right rows.length columns.length)
    change (parts.1.length : Rat) ≤ ((max rows.length columns.length : Nat) : Rat)
    exact_mod_cast countNat
  have kSmall := mul_le_mul_of_nonneg_right count nonnegative
  have epsSmall := mul_le_mul_of_nonneg_right oneN nonnegative
  intro player playerBound i hi k hk played
  change player < 2 at playerBound
  have cases : player = 0 ∨ player = 1 := by omega
  rcases cases with rfl | rfl
  · change i < rows.length at hi
    change k < rows.length at hk
    have positive := mul_pos rowPos played
    change 0 < originalRowMass rows.length x * p 0 i at positive
    rw [leftScale i hi] at positive
    have move := eq.leftDeviation (.original i) ((rowAction_mem_iff _ _ _).mpr hi)
      (.original k) ((rowAction_mem_iff _ _ _).mpr hk) positive
    have left := (abs_le.mp (original_rowPayoff_error shape eq nonnegative alternative hi)).2
    have right := (abs_le.mp (original_rowPayoff_error shape eq nonnegative alternative hk)).1
    have estimate : colMass * (a.expected k columns.length (p 1) - a.expected i columns.length (p 1)) ≤
        33 * n * ε := by
      rw [mul_sub, expected_mul_mass _ _ _ _ _ _ rightScale, expected_mul_mass _ _ _ _ _ _ rightScale]
      change _ ≤ 16 * (parts.1.length : Rat) * ε at left
      change -(16 * (parts.1.length : Rat) * ε) ≤ _ at right
      linarith only [move, left, right, kSmall, epsSmall]
    have gap : a.expected k columns.length (p 1) - a.expected i columns.length (p 1) ≤ 4224 * n^2 * ε := by
      calc
        _ ≤ (128 * n) * (33 * n * ε) :=
          scaled_gap (mul_pos (by norm_num : (0 : Rat) < 128) nPos) colLower (by positivity) estimate
        _ = _ := by ring
    simpa [n, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap
  · change i < columns.length at hi
    change k < columns.length at hk
    have positive := mul_pos colPos played
    change 0 < retainedColumnMass parts.1 parts.2 y ε * p 1 i at positive
    rw [rightScale i hi] at positive
    obtain ⟨c, hc, val, supported⟩ := column_representative length source eq nonnegative alternative hi
    obtain ⟨d, hd, altVal, _⟩ := column_representative length source eq nonnegative alternative hk
    have move := eq.rightDeviation c hc d hd (supported positive)
    rw [val, altVal, ← expected_mul_mass _ _ _ _ _ _ leftScale,
      ← expected_mul_mass _ _ _ _ _ _ leftScale, ← mul_sub] at move
    have gap := scaled_gap (mul_pos (by norm_num : (0 : Rat) < 64) nPos) rowLower nonnegative move
    have limit : 64 * n * ε ≤ 4224 * n^2 * ε :=
      mul_le_mul_of_nonneg_right (by linarith) nonnegative
    simpa [n, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap.trans limit

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
