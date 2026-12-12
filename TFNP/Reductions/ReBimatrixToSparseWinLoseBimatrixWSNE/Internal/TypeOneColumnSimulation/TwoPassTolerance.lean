import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Recovery

/-!
# Size-indexed tolerances for two successive type-one passes

A type-one pass loses at most a quadratic factor in the number of
actions. For a source tolerance inversely proportional to the
`degree`-th power of the size, increasing the degree by four and
reserving half the source tolerance suffices for both passes and
leaves room for rounding.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

def twoPassTolerance (coefficient degree actions : Nat) : Rational :=
  ⟨1, 2 * coefficient * 17088^2 * actions^(degree + 4)⟩

theorem twoPassTolerance_valid {coefficient degree actions : Nat}
    (coefficientPos : 0 < coefficient) (actionsPos : 0 < actions) :
    (twoPassTolerance coefficient degree actions).valid = true := by
  refine (Rational.valid_iff _).mpr ⟨?_, ?_⟩
  · change 0 < 2 * coefficient * 17088^2 * actions^(degree + 4)
    positivity
  · change (1 : Nat).gcd _ = 1
    exact Nat.gcd_one_left _

private theorem twoPassTolerance_toRat (coefficient degree actions : Nat) :
    (twoPassTolerance coefficient degree actions).toRat =
      1 / (2 * (coefficient : Rat) * 17088^2 * (actions : Rat)^(degree + 4)) := by
  rw [Rational.toRat_eq_div]
  change (1 : Rat) / ((2 * coefficient * 17088^2 * actions^(degree + 4) : Nat) : Rat) = _
  push_cast
  norm_num

/-- If the action count grows from `n` to `m` to `k`, the initial
tolerance and the intermediate tolerance are both small enough for
their respective recovery proofs. Their combined loss fits half the
source tolerance. -/
theorem twoPassTolerance_bounds {coefficient n m k : Nat} (degree : Nat)
    (coefficientPos : 0 < coefficient) (positive : 0 < n) (nm : n ≤ m) (mk : m ≤ k) :
    let ε := (twoPassTolerance coefficient degree k).toRat
    let η := 17088 * (m : Rat)^2 * ε
    0 ≤ ε ∧ 0 ≤ η ∧ ε ≤ 1 / (528 * (m : Rat)^2) ∧ η ≤ 1 / (528 * (n : Rat)^2) ∧
      17088 * (n : Rat)^2 * η ≤ 1 / (2 * (coefficient : Rat) * (n : Rat)^degree) := by
  dsimp only
  let ε := (twoPassTolerance coefficient degree k).toRat
  let η := 17088 * (m : Rat)^2 * ε
  have cOne : (1 : Rat) ≤ coefficient := by exact_mod_cast coefficientPos
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast positive
  have nmRat : (n : Rat) ≤ m := by exact_mod_cast nm
  have mkRat : (m : Rat) ≤ k := by exact_mod_cast mk
  have nPos : (0 : Rat) < n := by positivity
  have mPos : (0 : Rat) < m := nPos.trans_le nmRat
  have kPos : (0 : Rat) < k := mPos.trans_le mkRat
  have εNonnegative : 0 ≤ ε := by
    dsimp only [ε]
    rw [twoPassTolerance_toRat]
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (pow_nonneg kPos.le _))
  have ηNonnegative : 0 ≤ η := by dsimp only [η]; positivity
  have power : (n : Rat)^2 * (m : Rat)^2 * (n : Rat)^degree ≤ (k : Rat)^(degree + 4) := by
    calc
      _ ≤ (k : Rat)^2 * (k : Rat)^2 * (k : Rat)^degree := by
        have nk := nmRat.trans mkRat
        gcongr
      _ = _ := by rw [pow_add]; ring
  have final : 17088 * (n : Rat)^2 * η ≤ 1 / (2 * (coefficient : Rat) * (n : Rat)^degree) := by
    dsimp only [η, ε]
    rw [twoPassTolerance_toRat]
    have form : 17088 * (n : Rat)^2 * (17088 * (m : Rat)^2 *
        (1 / (2 * (coefficient : Rat) * 17088^2 * (k : Rat)^(degree + 4)))) =
        (17088^2 * (n : Rat)^2 * (m : Rat)^2) /
          (2 * (coefficient : Rat) * 17088^2 * (k : Rat)^(degree + 4)) := by ring
    rw [form]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have scaled := mul_le_mul_of_nonneg_left power (show (0 : Rat) ≤ 2 * (coefficient : Rat) * 17088^2 by positivity)
    linarith only [scaled]
  have final_le_one : 1 / (2 * (coefficient : Rat) * (n : Rat)^degree) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (1 : Rat) ≤ (n : Rat)^degree := one_le_pow₀ nOne
    nlinarith
  have middleSmall : η ≤ 1 / (528 * (n : Rat)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 528 * (n : Rat)^2 * η := by ring
      _ ≤ 17088 * (n : Rat)^2 * η := by gcongr; norm_num
      _ ≤ 1 := final.trans final_le_one
  have middle_le_one : η ≤ 1 := middleSmall.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith)
  have εSmall : ε ≤ 1 / (528 * (m : Rat)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 528 * (m : Rat)^2 * ε := by ring
      _ ≤ η := by dsimp only [η]; gcongr; norm_num
      _ ≤ 1 := middle_le_one
  exact ⟨εNonnegative, ηNonnegative, εSmall, middleSmall, final⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
