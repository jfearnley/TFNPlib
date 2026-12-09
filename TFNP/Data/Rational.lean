import PTime.Compile

/-!
# Exact rational arithmetic

Use an ordinary signed numerator and positive denominator. Syntactic
validity is checkable with Euclid's algorithm. Normalized arithmetic uses
the same algorithm to keep the representation in lowest terms.
-/

namespace TFNP

structure Rational where
  numerator : Int
  denominator : Nat
  deriving Repr, DecidableEq, PTime.Encoding.BinaryEncoding

namespace Rational

def gcd (a b : Nat) : Nat :=
  if _h : b = 0 then a else gcd b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem gcd_eq (a b : Nat) : gcd a b = Nat.gcd a b := by
  rw [gcd]
  split
  · rename_i h
    rw [h, Nat.gcd_zero_right]
  · rename_i h
    rw [gcd_eq b (a % b), Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm b a]
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))

def zero : Rational := ⟨0, 1⟩

def valid (r : Rational) : Bool :=
  r.denominator > 0 && gcd r.numerator.natAbs r.denominator == 1

theorem valid_iff (r : Rational) :
    r.valid = true ↔ 0 < r.denominator ∧ r.numerator.natAbs.gcd r.denominator = 1 := by
  simp [valid, gcd_eq]

def normalize (r : Rational) : Rational :=
  if r.denominator == 0 then zero
  else
    let divisor := gcd r.numerator.natAbs r.denominator
    ⟨r.numerator / Int.ofNat divisor, r.denominator / divisor⟩

def toRat (r : Rational) : Rat := mkRat r.numerator r.denominator

theorem normalize_fields (r : Rational) :
    r.normalize = ⟨r.toRat.num, r.toRat.den⟩ := by
  rcases r with ⟨n,d⟩
  by_cases hd : d = 0
  · subst d
    rfl
  · simp only [normalize, beq_iff_eq, hd, ↓reduceIte, gcd_eq, toRat]
    rw [← Rat.normalize_eq_mkRat hd, Rat.normalize_eq hd]
    rfl

theorem normalize_valid (r : Rational) : r.normalize.valid = true := by
  rw [normalize_fields, valid_iff]
  exact ⟨r.toRat.den_pos, Nat.coprime_iff_gcd_eq_one.mp r.toRat.reduced⟩

@[simp] theorem normalize_toRat (r : Rational) : r.normalize.toRat = r.toRat := by
  rw [normalize_fields]
  exact Rat.mkRat_self _

def negate (r : Rational) : Rational := ⟨-r.numerator, r.denominator⟩

def add (a b : Rational) : Rational :=
  normalize ⟨a.numerator * Int.ofNat b.denominator + b.numerator * Int.ofNat a.denominator,
    a.denominator * b.denominator⟩

def mul (a b : Rational) : Rational :=
  normalize ⟨a.numerator * b.numerator, a.denominator * b.denominator⟩

def le (a b : Rational) : Bool :=
  a.numerator * Int.ofNat b.denominator ≤ b.numerator * Int.ofNat a.denominator

theorem add_toRat (a b : Rational) (ha : a.denominator ≠ 0) (hb : b.denominator ≠ 0) :
    (a.add b).toRat = a.toRat + b.toRat := by
  rw [add, normalize_toRat]
  exact (Rat.mkRat_add_mkRat a.numerator b.numerator ha hb).symm

theorem mul_toRat (a b : Rational) :
    (a.mul b).toRat = a.toRat * b.toRat := by
  rw [mul, normalize_toRat]
  exact (Rat.mkRat_mul_mkRat a.numerator b.numerator a.denominator b.denominator).symm

theorem fields_of_valid (r : Rational) (h : r.valid = true) :
    r.toRat.num = r.numerator ∧ r.toRat.den = r.denominator := by
  obtain ⟨positive, reduced⟩ := (valid_iff r).mp h
  have nonzero := Nat.ne_of_gt positive
  unfold toRat
  rw [← Rat.normalize_eq_mkRat nonzero, Rat.num_normalize, Rat.den_normalize, reduced]
  simp

theorem le_iff (a b : Rational) (ha : a.valid = true) (hb : b.valid = true) :
    a.le b = true ↔ a.toRat ≤ b.toRat := by
  obtain ⟨aNum, aDen⟩ := fields_of_valid a ha
  obtain ⟨bNum, bDen⟩ := fields_of_valid b hb
  rw [Rat.le_iff, aNum, aDen, bNum, bDen]
  exact decide_eq_true_iff

ptime_compile valid
ptime_compile normalize

end Rational
end TFNP
