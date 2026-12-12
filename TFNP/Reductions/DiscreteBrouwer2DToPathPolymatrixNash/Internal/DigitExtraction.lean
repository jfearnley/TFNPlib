import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram
import Mathlib.Tactic

/-! # Arithmetic digit extraction away from the dyadic rounding bands -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open RegisterProgram

def extractDigit (s r : Rat) : Rat := clip ((40 * s) * clip (r - (1 / 2 - 1 / (40 * s))))

def digitRemainder (r b : Rat) : Rat := clip (2 * clip (r - clip ((1 / 2) * b)))

private theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min (max_le_max_right _ h) (le_refl _)

private theorem clip_of_nonpos (q : Rat) (small : q ≤ 0) : clip q = 0 := by
  rw [clip, max_eq_right small]
  exact min_eq_left (by decide)

private theorem clip_of_one_le (q : Rat) (large : 1 ≤ q) : clip q = 1 := by
  rw [clip, min_eq_right (large.trans (le_max_left ..))]

private theorem digit_low {s r : Rat} (small : r ≤ 1 / 2 - 1 / (40 * s)) :
    extractDigit s r = 0 := by
  rw [extractDigit, clip_of_nonpos _ (sub_nonpos.mpr small), mul_zero]
  exact clip_of_nonpos _ (le_refl _)

private theorem digit_high {s r : Rat} (size : 1 ≤ s) (large : 1 / 2 ≤ r) :
    extractDigit s r = 1 := by
  have scale : 0 < 40 * s := by linarith
  have close : 1 / (40 * s) ≤ r - (1 / 2 - 1 / (40 * s)) := by linarith
  have invBound : 1 / (40 * s) ≤ 1 := (div_le_one scale).mpr (by linarith)
  have lower := clip_mono close
  rw [clip_eq_of_inUnit (by positivity) invBound] at lower
  have unit : 40 * s * (1 / (40 * s)) = 1 := by field_simp
  rw [extractDigit]
  have product := mul_le_mul_of_nonneg_left lower scale.le
  rw [unit] at product
  exact clip_of_one_le _ product

/-- On a well-positioned value, extracting its highest bit leaves the
fractional part unchanged and removes the highest bit of its integer part.
The parameter `base` is the place value of the highest remaining bit. -/
theorem extract_digit_and_remainder (side base whole : Nat) (frac : Rat)
    (basePos : 0 < base) (fits : whole < 2 * base) (width : 2 * base ≤ side)
    (fracLow : 0 ≤ frac) (fracHigh : frac ≤ 39 / 40) :
    let point := ((whole : Rat) + frac) / (2 * (base : Rat))
    let bit : Rat := if whole < base then 0 else 1
    extractDigit side point = bit ∧
      digitRemainder point bit = ((whole % base : Nat) + frac) / (base : Rat) := by
  dsimp only
  have b : (0 : Rat) < (base : Rat) := by exact_mod_cast basePos
  have s : (1 : Rat) ≤ side := by exact_mod_cast (show 1 ≤ side by omega)
  have width' : 2 * (base : Rat) ≤ side := by exact_mod_cast width
  have bound : (whole : Rat) + 1 ≤ 2 * (base : Rat) := by
    exact_mod_cast (show whole + 1 ≤ 2 * base by omega)
  have den : (0 : Rat) < 2 * (base : Rat) := by positivity
  by_cases low : whole < base
  · rw [ite_eq_left low, Nat.mod_eq_of_lt low]
    have h : (whole : Rat) + 1 ≤ base := by exact_mod_cast (show whole + 1 ≤ base from low)
    have inv : 1 / (40 * (side : Rat)) ≤ 1 / (40 * (2 * (base : Rat))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have below : ((whole : Rat) + frac) / (2 * (base : Rat)) ≤
        1 / 2 - 1 / (40 * (2 * (base : Rat))) := by
      have product : (1 / 2 - 1 / (40 * (2 * (base : Rat)))) * (2 * (base : Rat)) =
          (base : Rat) - 1 / 40 := by
        field_simp [ne_of_gt b]
      rw [div_le_iff₀ den, product]
      linarith
    constructor
    · exact digit_low (by linarith)
    · unfold digitRemainder
      rw [mul_zero, clip_of_nonpos 0 (le_refl _), sub_zero]
      have lo : 0 ≤ ((whole : Rat) + frac) / (2 * (base : Rat)) := by positivity
      have hi : ((whole : Rat) + frac) / (2 * (base : Rat)) ≤ 1 := by
        rw [div_le_one den]
        linarith
      rw [clip_eq_of_inUnit lo hi]
      have scaled : 2 * (((whole : Rat) + frac) / (2 * (base : Rat))) =
          ((whole : Rat) + frac) / (base : Rat) := by field_simp
      rw [scaled]
      exact clip_eq_of_inUnit (by positivity) ((div_le_one b).mpr (by linarith))
  · rw [ite_eq_right low]
    have ge : base ≤ whole := by omega
    have hl : (base : Rat) ≤ whole := by exact_mod_cast ge
    have aboveHalf : 1 / 2 ≤ ((whole : Rat) + frac) / (2 * (base : Rat)) := by
      rw [le_div_iff₀ den]
      linarith
    refine ⟨digit_high s aboveHalf, ?_⟩
    have rest : whole - base < base := by omega
    have modEq : whole % base = whole - base := by
      rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt rest]
    have castSub : ((whole - base : Nat) : Rat) = (whole : Rat) - base := by
      exact Nat.cast_sub ge
    rw [modEq, castSub]
    unfold digitRemainder
    rw [mul_one, clip_eq_of_inUnit (x := 1 / 2) (by norm_num) (by norm_num)]
    have diff : ((whole : Rat) + frac) / (2 * (base : Rat)) - 1 / 2 =
        ((whole : Rat) - base + frac) / (2 * (base : Rat)) := by field_simp; ring
    rw [diff]
    have lo : 0 ≤ (whole : Rat) - base + frac := by linarith
    have hi : (whole : Rat) - base + frac ≤ base := by linarith
    rw [clip_eq_of_inUnit (div_nonneg lo den.le) ((div_le_one den).mpr (by linarith))]
    have scaled : 2 * (((whole : Rat) - base + frac) / (2 * (base : Rat))) =
        ((whole : Rat) - base + frac) / (base : Rat) := by field_simp
    rw [scaled]
    exact clip_eq_of_inUnit (div_nonneg lo b.le) ((div_le_one b).mpr hi)

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
