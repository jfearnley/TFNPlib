import TFNP.Data.Rational
import TFNP.Data.RationalOrder

/-!
# Rational arithmetic with positive denominators

A fixed number of verifier operations can use unreduced intermediates.
All comparisons are by cross multiplication, and the theorems identify
these computations with Lean's rational arithmetic.
-/

namespace TFNP.Rational

def addRaw (a b : Rational) : Rational :=
  ⟨a.numerator * Int.ofNat b.denominator + b.numerator * Int.ofNat a.denominator,
    a.denominator * b.denominator⟩

def mulRaw (a b : Rational) : Rational :=
  ⟨a.numerator * b.numerator, a.denominator * b.denominator⟩

def subRaw (a b : Rational) : Rational := a.addRaw b.negate

def one : Rational := ⟨1, 1⟩

theorem toRat_eq_div (a : Rational) : a.toRat = (a.numerator : Rat) / a.denominator :=
  Rat.mkRat_eq_div _ _

@[simp] theorem toRat_zero : zero.toRat = 0 := rfl
@[simp] theorem toRat_one : one.toRat = 1 := rfl

@[simp] theorem negate_pos (a : Rational) :
    0 < a.negate.denominator ↔ 0 < a.denominator := Iff.rfl

theorem addRaw_pos {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    0 < (a.addRaw b).denominator := Nat.mul_pos ha hb

theorem mulRaw_pos {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    0 < (a.mulRaw b).denominator := Nat.mul_pos ha hb

theorem subRaw_pos {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    0 < (a.subRaw b).denominator := addRaw_pos ha hb

@[simp] theorem negate_toRat (a : Rational) : a.negate.toRat = -a.toRat := by
  simp [toRat_eq_div, negate, neg_div]

theorem addRaw_toRat {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    (a.addRaw b).toRat = a.toRat + b.toRat :=
  (Rat.mkRat_add_mkRat a.numerator b.numerator ha.ne' hb.ne').symm

@[simp] theorem mulRaw_toRat (a b : Rational) : (a.mulRaw b).toRat = a.toRat * b.toRat :=
  (Rat.mkRat_mul_mkRat a.numerator b.numerator a.denominator b.denominator).symm

theorem subRaw_toRat {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    (a.subRaw b).toRat = a.toRat - b.toRat := by
  rw [subRaw, addRaw_toRat ha ((negate_pos b).mpr hb), negate_toRat, sub_eq_add_neg]

theorem le_iff_of_pos {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    a.le b = true ↔ a.toRat ≤ b.toRat := by
  have da : (0 : Rat) < a.denominator := by exact_mod_cast ha
  have db : (0 : Rat) < b.denominator := by exact_mod_cast hb
  rw [toRat_eq_div, toRat_eq_div, div_le_div_iff₀ da db, le, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

end TFNP.Rational
