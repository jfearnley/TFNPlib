import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.SampleEffect
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Sampling

/-! # Coordinate evolution and the centered accumulators -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram

def contraction (side : Nat) : Rat := 1 - 1 / side

theorem contraction_range (side : Nat) (valid : 0 < side) : 0 ≤ contraction side ∧ contraction side ≤ 1 := by
  have one : 1 ≤ (side : Rat) := by exact_mod_cast (show 1 ≤ side by omega)
  have p : (0 : Rat) < side := by positivity
  unfold contraction
  have le := (div_le_one p).mpr one
  constructor <;> linarith [show (0 : Rat) ≤ 1 / side by positivity]

private theorem half_value : (⟨1, 2⟩ : Rational).toRat = 1/2 := by norm_num [Rational.toRat_eq_div]
private theorem quarter_value : (⟨1, 4⟩ : Rational).toRat = 1/4 := by norm_num [Rational.toRat_eq_div]
private theorem twice_value : (⟨2, 1⟩ : Rational).toRat = 2 := by norm_num [Rational.toRat_eq_div]

theorem prepare_correct (side : Nat) (valid : 0 < side) (s : State) (bounds : InUnit s) :
    let t := run (prepare side) s
    t 0 = contraction side * s 0 ∧ t 1 = contraction side * s 1 ∧
      t 2 = 1/4 + s 0/2 ∧ t 3 = 1/4 + s 1/2 := by
  have contract : (⟨((side-1 : Nat) : Int), side⟩ : Rational).toRat = contraction side := by
    have cast : ((side - 1 : Nat) : Rat) = (side : Rat) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ side by omega), Nat.cast_one]
    rw [Rational.toRat_eq_div, Int.cast_natCast, cast, contraction, sub_div,
      div_self (by positivity : (side : Rat) ≠ 0)]
  have divHalf (i : Nat) : clip ((2 : Rat)⁻¹ * s i) = s i / 2 := by
    rw [show (2 : Rat)⁻¹ * s i = s i / 2 by ring]
    exact clip_eq_of_inUnit (by linarith [(bounds i).1]) (by linarith [(bounds i).2])
  have acc (i : Nat) : clip (s i / 2 + (4 : Rat)⁻¹) = (4 : Rat)⁻¹ + s i / 2 := by
    rw [← one_div, clip_eq_of_inUnit (by linarith [(bounds i).1]) (by linarith [(bounds i).2]), add_comm]
  have contractIn (i : Nat) : clip (contraction side * s i) = contraction side * s i := by
    have validContract := contraction_range side valid
    exact clip_eq_of_inUnit (mul_nonneg validContract.1 (bounds i).1)
      ((mul_le_of_le_one_right validContract.1 (bounds i).2).trans validContract.2)
  have fixedQuarter : clip quarter.toRat = (4 : Rat)⁻¹ := by
    rw [show quarter.toRat = 1/4 from quarter_value, one_div]
    exact clip_eq_of_inUnit (by norm_num) (by norm_num)
  simp [prepare, run, Step.run, Step.gateAt, Gate.eval, half, half_value,
    clip_clip, clip_eq_of_inUnit (bounds 0).1 (bounds 0).2, clip_eq_of_inUnit (bounds 1).1 (bounds 1).2]
  rw [contract, contractIn, contractIn, fixedQuarter, divHalf, divHalf, acc, acc]
  simp

theorem nextSample_correct (side : Nat) (valid : 0 < side) (s : State) (bounds : InUnit s)
    (in0 : s 0 + 1/(20*(side : Rat)) ≤ 1) (in1 : s 1 + 1/(20*(side : Rat)) ≤ 1) :
    let t := run (nextSample side) s
    t 0 = s 0 + 1/(20*(side : Rat)) ∧ t 1 = s 1 + 1/(20*(side : Rat)) ∧
      t 2 = s 2 ∧ t 3 = s 3 := by
  have raw : (⟨1, 20 * side⟩ : Rational).toRat = 1/(20*(side : Rat)) := by
    norm_num [Rational.toRat_eq_div, Nat.cast_mul]
  have den : (0 : Rat) < 20*(side : Rat) := by positivity
  have p : (1 : Rat) ≤ side := by exact_mod_cast (show 1 ≤ side by omega)
  have limit : 1 / (20*(side : Rat)) ≤ 1 := (div_le_one den).mpr (by linarith)
  have step : clip (1/(20*(side : Rat))) = 1/(20*(side : Rat)) :=
    clip_eq_of_inUnit (by positivity) limit
  simp [nextSample, run, Step.run, Step.gateAt, Gate.eval, raw, clip_clip,
    clip_eq_of_inUnit (bounds 0).1 (bounds 0).2, clip_eq_of_inUnit (bounds 1).1 (bounds 1).2,
    clip_eq_of_inUnit (bounds 2).1 (bounds 2).2, clip_eq_of_inUnit (bounds 3).1 (bounds 3).2]
  rw [show (side : Rat)⁻¹ * (20 : Rat)⁻¹ = 1 / (20 * (side : Rat)) by simp [one_div, mul_inv_rev], step]
  rw [clip_eq_of_inUnit (add_nonneg (bounds 0).1 (by positivity)) in0,
    clip_eq_of_inUnit (add_nonneg (bounds 1).1 (by positivity)) in1]
  simp

private theorem clip_after_double (q : Rat) : clip (2 * clip q) = clip (2*q) := by
  by_cases low : q ≤ 0
  · unfold clip
    have twoLow : 2*q ≤ 0 := by linarith
    simp [max_eq_right low, max_eq_right twoLow]
  · by_cases high : 1 ≤ q
    · have qClip : clip q = 1 := by
        unfold clip
        rw [min_eq_right (high.trans (le_max_left ..))]
      have twoClip : clip (2*q) = 1 := by
        unfold clip
        rw [min_eq_right ((show 1 ≤ 2*q by linarith).trans (le_max_left ..))]
      rw [qClip, twoClip]
      norm_num [clip]
    · rw [clip_eq_of_inUnit (le_of_not_ge low) (le_of_not_ge high)]

theorem finish_correct (s : State) (bounds : InUnit s) :
    run finish s 0 = clip (2 * (s 2 - 1/4)) ∧ run finish s 1 = clip (2 * (s 3 - 1/4)) := by
  have quarterClip : clip quarter.toRat = (4 : Rat)⁻¹ := by
    rw [show quarter.toRat = 1/4 from quarter_value, one_div]
    exact clip_eq_of_inUnit (by norm_num) (by norm_num)
  simp [finish, run, Step.run, Step.gateAt, Gate.eval, twice_value, quarterClip, clip_clip,
    clip_eq_of_inUnit (bounds 2).1 (bounds 2).2,
    clip_eq_of_inUnit (bounds 3).1 (bounds 3).2, clip_after_double]
  rw [clip_eq_of_inUnit (x := (4 : Rat)⁻¹) (by norm_num) (by norm_num)]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
