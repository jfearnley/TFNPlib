import TFNP.Data.Polymatrix.PayoffScaling
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.PayoffRecovery

/-!
# Equilibrium after conditioning on the retained dual actions

Compare each supported recovered action with every source action. The
passive player has equal-payoff representatives in the simulated game.
For the active player, the row payoff estimate bounds the error on each
side of the deviation inequality.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix F, Lemmas 36–37 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A6).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix

/-- Conditioning on the retained actions recovers an approximate WSNE
with at most quadratic amplification in the larger source dimension. -/
theorem normalized_wellSupported {rows columns : List Unit} {a b : PayoffMatrix} {ε : Rat}
    {x : RowAction → Rat} {y : ColumnAction → Rat}
    (source : SourcePayoffs rows.length columns.length a b)
    (npos : 0 < max rows.length columns.length)
    (shape : ∀ j < columns.length, BimatrixStageTwo.ColumnShape ((List.range rows.length).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows.length columns.length a b ε x y) (nonnegative : 0 ≤ ε)
    (small : 1200 * ((max rows.length columns.length : Nat) : Rat)^2 * ε < 1)
    (p : Nat → Nat → Rat)
    (leftScale : ∀ i < rows.length, originalRowMass rows.length x * p 0 i = x (.original i))
    (rightScale : let selected := pairs rows.length columns.length a
      ∀ j < columns.length, retainedColumnMass selected (untouchedColumns selected columns.length) y ε * p 1 j =
        columnWeight selected ε y j) :
    (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).WellSupported
      (5800 * ((max rows.length columns.length : Nat) : Rat)^2 * ε) p := by
  let n : Rat := ((max rows.length columns.length : Nat) : Rat)
  let selected := pairs rows.length columns.length a
  let rowMass := originalRowMass rows.length x
  let colMass := retainedColumnMass selected (untouchedColumns selected columns.length) y ε
  have oneN : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ max rows.length columns.length by omega)
  have nPos : 0 < n := by linarith
  have nSquare : n ≤ n^2 := by nlinarith [mul_le_mul_of_nonneg_left oneN nPos.le]
  have targetSmall : ε < 1 / (5 * n) := by
    have size : 5 * n ≤ 1200 * n^2 := by nlinarith
    apply (lt_div_iff₀ (by positivity : 0 < 5 * n)).mpr
    calc
      ε * (5 * n) = (5 * n) * ε := mul_comm ..
      _ ≤ (1200 * n^2) * ε := mul_le_mul_of_nonneg_right size nonnegative
      _ < 1 := small
  have rightResponse := (response_floors source npos shape eq).2
  rw [← Nat.cast_max] at rightResponse
  obtain ⟨c, hc, large⟩ := rightResponse
  have alternative : ∃ j ∈ columnsFor rows.length columns.length a,
      ε < tablePayoff (rowsFor rows.length columns.length a) x (rightPayoff b j) :=
    ⟨c, hc, targetSmall.trans_le large⟩
  have rowLower : 1 / (100 * n) ≤ rowMass := (recovery_mass_bounds source npos shape eq nonnegative small).1
  have colLower : 1 / (200 * n) ≤ colMass := (recovery_mass_bounds source npos shape eq nonnegative small).2
  have rowPos : 0 < rowMass := lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) nPos)) rowLower
  have colPos : 0 < colMass := lt_of_lt_of_le (one_div_pos.mpr (mul_pos (by norm_num) nPos)) colLower
  have count : (selected.length : Rat) ≤ n := by
    have upper := List.length_filterMap_le (rowPair columns.length a) (List.range rows.length)
    rw [List.length_range] at upper
    dsimp [selected, pairs, n]
    exact_mod_cast upper.trans (le_max_left rows.length columns.length)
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
        29 * n * ε := by
      rw [mul_sub, expected_mul_mass _ _ _ _ _ _ rightScale, expected_mul_mass _ _ _ _ _ _ rightScale]
      change _ ≤ 14 * (selected.length : Rat) * ε at left
      change -(14 * (selected.length : Rat) * ε) ≤ _ at right
      linarith only [move, left, right, kSmall, epsSmall]
    have gap : a.expected k columns.length (p 1) - a.expected i columns.length (p 1) ≤ 5800 * n^2 * ε := by
      calc
        _ ≤ (200 * n) * (29 * n * ε) := scaled_gap (by positivity) colLower (by positivity) estimate
        _ = _ := by ring
    simpa [n, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap
  · change i < columns.length at hi
    change k < columns.length at hk
    have positive := mul_pos colPos played
    change 0 < retainedColumnMass selected (untouchedColumns selected columns.length) y ε * p 1 i at positive
    rw [rightScale i hi] at positive
    obtain ⟨c, hc, val, supported⟩ := column_representative source shape eq nonnegative alternative hi
    obtain ⟨d, hd, altVal, _⟩ := column_representative source shape eq nonnegative alternative hk
    have move := eq.rightDeviation c hc d hd (supported positive)
    rw [val, altVal, ← expected_mul_mass _ _ _ _ _ _ leftScale,
      ← expected_mul_mass _ _ _ _ _ _ leftScale, ← mul_sub] at move
    have gap := scaled_gap (by positivity) rowLower nonnegative move
    have limit : 100 * n * ε ≤ 5800 * n^2 * ε := by
      have size : 100 * n ≤ 5800 * n^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right size nonnegative
    simpa [n, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap.trans limit

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
