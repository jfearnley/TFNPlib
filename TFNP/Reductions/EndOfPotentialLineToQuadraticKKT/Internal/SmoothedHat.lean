import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational smoothing of the lattice interpolation weights

Averaging the tent weight over a short interval gives a piecewise
quadratic weight. Both the average and its derivative can be evaluated
using rational arithmetic. The error estimate below gives a first
order expansion without introducing real-valued computation.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

def positivePart (a : Rat) : Rat := max 0 a

def integratedPositivePart (a : Rat) : Rat := (positivePart a)^2/2

theorem positivePart_mono : Monotone positivePart :=
  fun _ _ h => max_le_max le_rfl h

theorem positivePart_sub_le {a b : Rat} (order : a ≤ b) :
    positivePart b-positivePart a ≤ b-a := by
  by_cases below : b ≤ 0
  · simp [positivePart, max_eq_left below, max_eq_left (order.trans below), sub_nonneg.mpr order]
  · rw [positivePart, max_eq_right (le_of_not_ge below)]
    exact sub_le_sub_left (le_max_right ..) _

private theorem abs_positivePart_sub_le (x y : Rat) :
    |positivePart x-positivePart y| ≤ |x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (positivePart_mono h)), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact positivePart_sub_le h
  · rw [abs_of_nonneg (sub_nonneg.mpr (positivePart_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact positivePart_sub_le h

theorem integratedPositivePart_remainder (a step : Rat) :
    let rem := integratedPositivePart (a+step)-integratedPositivePart a-step*positivePart a
    0 ≤ rem ∧ rem ≤ step^2/2 := by
  rcases le_total 0 a with a0 | a0 <;> rcases le_total 0 (a+step) with b0 | b0
  · simp only [integratedPositivePart,positivePart,max_eq_right a0,max_eq_right b0]
    constructor <;> nlinarith only [sq_nonneg step]
  · simp only [integratedPositivePart,positivePart,max_eq_right a0,max_eq_left b0]
    constructor <;> nlinarith only [mul_nonneg a0 (neg_nonneg.mpr b0),sq_nonneg a,sq_nonneg (a+step)]
  · simp only [integratedPositivePart,positivePart,max_eq_left a0,max_eq_right b0,sub_zero,mul_zero]
    constructor <;> nlinarith only [mul_nonneg (neg_nonneg.mpr a0) b0,sq_nonneg a,sq_nonneg (a+step)]
  · have nonneg : 0 ≤ step^2 / 2 := by positivity
    simpa [integratedPositivePart,positivePart,max_eq_left a0,max_eq_left b0] using nonneg

def tent (a : Rat) : Rat :=
  positivePart (a+1)-2*positivePart a+positivePart (a-1)

def tentPrimitive (a : Rat) : Rat :=
  integratedPositivePart (a+1)-2*integratedPositivePart a+integratedPositivePart (a-1)

theorem tent_eq (a : Rat) : tent a = max 0 (1-|a|) := by
  rcases le_total 0 a with a0 | a0
  · rw [abs_of_nonneg a0]
    rcases le_total 1 a with hi | lo
    · have ap : 0 ≤ a+1 := by linarith
      simp only [tent,positivePart,max_eq_right ap,max_eq_right a0,max_eq_right (sub_nonneg.mpr hi),
        max_eq_left (sub_nonpos.mpr hi)]
      ring
    · have ap : 0 ≤ a+1 := by linarith
      simp only [tent,positivePart,max_eq_right ap,max_eq_right a0,max_eq_left (sub_nonpos.mpr lo),
        max_eq_right (sub_nonneg.mpr lo)]
      ring
  · rw [abs_of_nonpos a0]
    have am : a-1 ≤ 0 := by linarith
    rcases le_total 0 (a+1) with hi | lo
    · have complement : 0 ≤ 1-(-a) := by linarith
      simp only [tent,positivePart,max_eq_right hi,max_eq_left a0,max_eq_left am,
        max_eq_right complement]
      ring
    · have complement : 1+a ≤ 0 := by linarith
      simp [tent,positivePart,max_eq_left lo,max_eq_left a0,max_eq_left am,max_eq_left complement]

theorem tent_lipschitz (a b : Rat) : |tent a-tent b| ≤ |a-b| := by
  simp only [tent_eq]
  change |positivePart (1-|a|)-positivePart (1-|b|)| ≤ |a-b|
  apply (abs_positivePart_sub_le ..).trans
  rw [show 1-|a|-(1-|b|) = |b|-|a| by ring,abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub a b

theorem tentPrimitive_remainder (a step : Rat) :
    |tentPrimitive (a+step)-tentPrimitive a-step*tent a| ≤ step^2 := by
  have pos := integratedPositivePart_remainder (a+1) step
  have mid := integratedPositivePart_remainder a step
  have neg := integratedPositivePart_remainder (a-1) step
  rw [show a+1+step = a+step+1 by ring] at pos
  rw [show a-1+step = a+step-1 by ring] at neg
  unfold tentPrimitive tent
  exact abs_le.mpr ⟨by linarith only [pos.1,mid.2,neg.1], by linarith only [pos.2,mid.1,neg.2]⟩

def averagedTent (radius a : Rat) : Rat :=
  (tentPrimitive (a+radius)-tentPrimitive (a-radius))/(2*radius)

def averagedTentSlope (radius a : Rat) : Rat :=
  (tent (a+radius)-tent (a-radius))/(2*radius)

theorem averagedTent_remainder (radius a step : Rat) (radiusPos : 0 < radius) :
    |averagedTent radius (a+step)-averagedTent radius a-step*averagedTentSlope radius a| ≤
      step^2/radius := by
  let rem (z : Rat) := tentPrimitive (z+step)-tentPrimitive z-step*tent z
  have eq :
      averagedTent radius (a+step)-averagedTent radius a-step*averagedTentSlope radius a =
        (rem (a+radius)-rem (a-radius))/(2*radius) := by
    unfold averagedTent averagedTentSlope rem
    rw [show a+step+radius = a+radius+step by ring,show a+step-radius = a-radius+step by ring]
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 2*radius)]
  apply (div_le_iff₀ (by positivity : 0 < 2*radius)).mpr
  have eqRight : step^2/radius*(2*radius) = 2*step^2 := by field_simp
  rw [eqRight]
  have upper := tentPrimitive_remainder (a+radius) step
  have lower := tentPrimitive_remainder (a-radius) step
  rw [sub_eq_add_neg]
  exact (abs_add_le ..).trans (by rw [abs_neg]; linarith only [upper,lower])

theorem tentPrimitive_of_le_neg_one (a : Rat) (below : a ≤ -1) :
    tentPrimitive a = 0 := by
  have addition : a+1 ≤ 0 := by linarith
  have middle : a ≤ 0 := by linarith
  have subtraction : a-1 ≤ 0 := by linarith
  simp [tentPrimitive,integratedPositivePart,positivePart,max_eq_left addition,
    max_eq_left middle,max_eq_left subtraction]

theorem tentPrimitive_of_one_le (a : Rat) (above : 1 ≤ a) :
    tentPrimitive a = 1 := by
  have addition : 0 ≤ a+1 := by linarith
  have middle : 0 ≤ a := by linarith
  have subtraction : 0 ≤ a-1 := by linarith
  simp only [tentPrimitive,integratedPositivePart,positivePart,max_eq_right addition,
    max_eq_right middle,max_eq_right subtraction]
  ring

theorem averagedTent_of_le_neg (radius a : Rat) (pos : 0 ≤ radius) (below : a ≤ -(1+radius)) :
    averagedTent radius a = 0 ∧ averagedTentSlope radius a = 0 := by
  have left : a-radius ≤ -1 := by linarith
  have right : a+radius ≤ -1 := by linarith
  have tentZero (z : Rat) (h : z ≤ -1) : tent z = 0 := by
    have neg : z ≤ 0 := by linarith
    rw [tent_eq,abs_of_nonpos neg,max_eq_left (by linarith)]
  simp [averagedTent,averagedTentSlope,tentPrimitive_of_le_neg_one _ left,tentPrimitive_of_le_neg_one _ right,
    tentZero _ left,tentZero _ right]

theorem averagedTent_of_pos_le (radius a : Rat) (pos : 0 ≤ radius) (above : 1+radius ≤ a) :
    averagedTent radius a = 0 ∧ averagedTentSlope radius a = 0 := by
  have left : 1 ≤ a-radius := by linarith
  have right : 1 ≤ a+radius := by linarith
  have tentZero (z : Rat) (h : 1 ≤ z) : tent z = 0 := by
    have nonneg : 0 ≤ z := by linarith
    rw [tent_eq,abs_of_nonneg nonneg,max_eq_left (by linarith)]
  simp [averagedTent,averagedTentSlope,tentPrimitive_of_one_le _ left,tentPrimitive_of_one_le _ right,
    tentZero _ left,tentZero _ right]

theorem averagedTentSlope_lipschitz (radius a b : Rat) (radiusPos : 0 < radius) :
    |averagedTentSlope radius a-averagedTentSlope radius b| ≤ |a-b|/radius := by
  unfold averagedTentSlope
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*radius)]
  apply (div_le_iff₀ (by positivity : 0 < 2*radius)).mpr
  have eq : |a-b|/radius*(2*radius) = 2*|a-b| := by field_simp
  rw [eq,show tent (a+radius)-tent (a-radius)-(tent (b+radius)-tent (b-radius)) =
    (tent (a+radius)-tent (b+radius)) + -(tent (a-radius)-tent (b-radius)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  have lower := tent_lipschitz (a-radius) (b-radius)
  have upper := tent_lipschitz (a+radius) (b+radius)
  rw [sub_sub_sub_cancel_right] at lower
  rw [add_sub_add_right_eq_sub] at upper
  linarith only [lower,upper]

end TFNP.QuadraticKKT.StaircaseSmoothing
