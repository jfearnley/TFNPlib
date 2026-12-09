module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Reading grid addresses with continuous arithmetic gates

An arithmetic circuit uses a ramp below each integer threshold. When the
input stays outside the ramp, each extracted digit is an exact Boolean bit,
and subtracting its place value preserves the safe fractional part.
-/

namespace TFNP.MeteredSubdivision

@[expose] public section

def addressBit (margin value : ℚ) (cut : Nat) : ℚ :=
  min 1 (max 0 ((value-(cut : ℚ)+margin)/margin))

theorem addressBit_above (margin value : ℚ) (cut : Nat) (positive : 0 < margin)
    (above : (cut : ℚ) ≤ value) : addressBit margin value cut = 1 := by
  have divide : 1 ≤ (value-(cut : ℚ)+margin)/margin := by
    apply (le_div_iff₀ positive).mpr
    linarith
  exact min_eq_left (divide.trans (le_max_right ..))

theorem addressBit_below (margin value : ℚ) (cut : Nat) (positive : 0 < margin)
    (below : value+margin ≤ (cut : ℚ)) : addressBit margin value cut = 0 := by
  have divide : (value-(cut : ℚ)+margin)/margin ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) positive.le
  unfold addressBit
  rw [max_eq_left divide]
  norm_num

/-- Return the address bits from most to least significant. -/
def softAddress (margin : ℚ) : Nat → ℚ → List ℚ
  | 0, _ => []
  | width+1, value =>
    let cut := (2 : Nat)^width
    let bit := addressBit margin value cut
    bit :: softAddress margin width (value-(cut : ℚ)*bit)

def gridAddress : Nat → Nat → List Bool
  | 0, _ => []
  | width+1, value =>
    let cut := (2 : Nat)^width
    if cut ≤ value then true :: gridAddress width (value-cut)
    else false :: gridAddress width value

theorem softAddress_length (width : Nat) (margin value : ℚ) : (softAddress margin width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [softAddress,List.length_cons,ih]

theorem softAddress_exact (width value : Nat) (margin fraction : ℚ) (fits : value < 2^width)
    (marginPos : 0 < margin) (fractionNonneg : 0 ≤ fraction) (fractionSafe : fraction+margin ≤ 1) :
    softAddress margin width ((value : ℚ)+fraction) =
      (gridAddress width value).map (fun bit => if bit then (1 : ℚ) else 0) := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    let cut := (2 : Nat)^width
    have widthFits : value < cut*2 := by simpa only [pow_succ] using fits
    by_cases upper : cut ≤ value
    · have upperRat : (cut : ℚ) ≤ value := by exact_mod_cast upper
      have bit : addressBit margin ((value : ℚ)+fraction) cut = 1 :=
        addressBit_above margin _ cut marginPos (by linarith)
      have remaining : value-cut < cut := by omega
      have next : (value : ℚ)+fraction-(cut : ℚ)*1 = ((value-cut : Nat) : ℚ)+fraction := by
        rw [Nat.cast_sub upper]
        ring
      change addressBit margin ((value : ℚ)+fraction) cut :: _ = _
      rw [bit,next]
      simp only [gridAddress,ite_eq_left (show 2^width ≤ value from upper),List.map_cons,↓reduceIte]
      exact congrArg (1 :: ·) (ih _ remaining)
    · have lower : value < cut := Nat.lt_of_not_ge upper
      have lowerRat : (value : ℚ)+1 ≤ (cut : ℚ) := by exact_mod_cast lower
      have bit : addressBit margin ((value : ℚ)+fraction) cut = 0 :=
        addressBit_below margin _ cut marginPos (by linarith)
      change addressBit margin ((value : ℚ)+fraction) cut :: _ = _
      rw [bit,mul_zero,sub_zero]
      simp only [gridAddress,ite_eq_right (show ¬2^width ≤ value from upper),List.map_cons]
      exact congrArg (0 :: ·) (ih _ lower)

end

end TFNP.MeteredSubdivision
