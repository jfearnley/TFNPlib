import TFNP.Reductions.ContinuousLocalOptToLocalOpt.Rounding
import TFNP.Data.RationalArithmetic
import TFNP.Data.RationalRounding

/-! # Binary integer computations for the rounded local search -/

namespace TFNP.ContinuousLocalOpt

def roundCoordinate (input : Nat × Rational) : Nat :=
  let (m, p) := input
  ((p.numerator * Int.ofNat m) / Int.ofNat p.denominator).toNat

theorem roundCoordinate_eq (m : Nat) (p : Rational) :
    roundCoordinate (m, p) = (p.toRat * (m : Rat)).floor.toNat := by
  have eq : p.toRat * (m : Rat) = ((p.numerator * (m : Int) : Int) : Rat) / p.denominator := by
    rw [Rational.toRat_eq_div, Int.cast_mul, Int.cast_natCast]
    ring
  rw [eq]
  exact congrArg Int.toNat (Rat.floor_intCast_div_natCast (p.numerator * m) p.denominator).symm

def integerCost (input : Rational × Rational) : Int :=
  let (ε, p) := input
  p.numerator * (Int.ofNat ε.denominator * 2) /
    Int.ofNat (p.denominator * ε.numerator.toNat)

theorem integerCost_eq (ε p : Rational) (epsNum : 0 < ε.numerator)
    (epsDen : 0 < ε.denominator) (pDen : 0 < p.denominator) :
    integerCost (ε, p) = floorCost (ε.toRat / 2) p.toRat := by
  have dε : (0 : Rat) < (ε.denominator : Rat) := by exact_mod_cast epsDen
  have dp : (0 : Rat) < (p.denominator : Rat) := by exact_mod_cast pDen
  have ne : (0 : Rat) < (ε.numerator : Rat) := by exact_mod_cast epsNum
  have nEps : ((ε.numerator.toNat : Nat) : Rat) = (ε.numerator : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg epsNum.le
  have frac : p.toRat / (ε.toRat / 2) =
      ((p.numerator * ((ε.denominator : Int) * 2) : Int) : Rat) /
        (p.denominator * ε.numerator.toNat : Nat) := by
    rw [Rational.toRat_eq_div, Rational.toRat_eq_div, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_mul, nEps]
    field_simp [dε.ne', dp.ne', ne.ne']
  unfold floorCost
  rw [frac]
  exact (Rat.floor_intCast_div_natCast _ _).symm

ptime_compile roundCoordinate
ptime_compile integerCost

end TFNP.ContinuousLocalOpt
