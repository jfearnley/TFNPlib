import TFNP.Data.RationalArithmetic
import TFNP.Data.Polymatrix.TwoAction

/-!
# Exact payoff differences in two-action games

Evaluate a payoff matrix at the other player’s rational probability
and compare the difference between the two actions with a tolerance.
-/

namespace TFNP.Polymatrix

namespace Matrix₂

def positive (m : Matrix₂) : Prop :=
  0 < m.zeroZero.denominator ∧ 0 < m.zeroOne.denominator ∧
    0 < m.oneZero.denominator ∧ 0 < m.oneOne.denominator

def valid (m : Matrix₂) : Bool :=
  m.zeroZero.valid && m.zeroOne.valid && m.oneZero.valid && m.oneOne.valid

theorem positive_of_valid (m : Matrix₂) (h : m.valid = true) : m.positive := by
  simp only [valid, Bool.and_eq_true, Rational.valid_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.2.1, h.1.2.1, h.2.1⟩

def gainRaw (m : Matrix₂) (p : Rational) : Rational :=
  let fromZero := (Rational.one.subRaw p).mulRaw (m.oneZero.subRaw m.zeroZero)
  let fromOne := p.mulRaw (m.oneOne.subRaw m.zeroOne)
  fromZero.addRaw fromOne

theorem gainRaw_pos {m : Matrix₂} {p : Rational} (hm : m.positive) (hp : 0 < p.denominator) :
    0 < (m.gainRaw p).denominator :=
  Rational.addRaw_pos
    (Rational.mulRaw_pos (Rational.subRaw_pos (by decide) hp) (Rational.subRaw_pos hm.2.2.1 hm.1))
    (Rational.mulRaw_pos hp (Rational.subRaw_pos hm.2.2.2 hm.2.1))

theorem gainRaw_toRat {m : Matrix₂} {p : Rational} (hm : m.positive) (hp : 0 < p.denominator) :
    (m.gainRaw p).toRat = m.gain p.toRat := by
  unfold gainRaw
  rw [Rational.addRaw_toRat
    (Rational.mulRaw_pos (Rational.subRaw_pos (by decide) hp) (Rational.subRaw_pos hm.2.2.1 hm.1))
    (Rational.mulRaw_pos hp (Rational.subRaw_pos hm.2.2.2 hm.2.1))]
  simp only [Rational.mulRaw_toRat, Rational.subRaw_toRat (show 0 < Rational.one.denominator by decide) hp,
    Rational.subRaw_toRat hm.2.2.1 hm.1, Rational.subRaw_toRat hm.2.2.2 hm.2.1,
    Rational.toRat_one, gain, expected, entry]
  ring

end Matrix₂

abbrev Interaction := Matrix₂ × Rational

def Edge₂.validPayoffs (edge : Edge₂) : Bool := edge.leftPayoff.valid && edge.rightPayoff.valid

def checkGain (ε p gain : Rational) : Bool :=
  (p.numerator == 0 || gain.negate.le ε) &&
  (p.numerator == Int.ofNat p.denominator || gain.le ε)

theorem checkGain_correct {ε p gain : Rational}
    (he : 0 < ε.denominator) (hp : 0 < p.denominator)
    (hg : 0 < gain.denominator) (bounded : InUnit p.toRat) :
    checkGain ε p gain = true ↔ WellSupported ε.toRat p.toRat gain.toRat := by
  have zero : p.toRat = 0 ↔ p.numerator = 0 := Rat.mkRat_eq_zero hp.ne'
  have one : p.toRat = 1 ↔ p.numerator = Int.ofNat p.denominator := by
    change mkRat p.numerator p.denominator = mkRat 1 1 ↔ _
    rw [Rat.mkRat_eq_iff hp.ne' (by decide)]
    simp
  rw [checkGain, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    Rational.le_iff_of_pos ((Rational.negate_pos gain).mpr hg) he, Rational.le_iff_of_pos hg he,
    Rational.negate_toRat, ← zero, ← one, WellSupported]
  have first : p.toRat = 0 ↔ ¬ 0 < p.toRat := by
    simp only [not_lt]
    exact ⟨fun h => h.le, fun h => le_antisymm h bounded.1⟩
  have second : p.toRat = 1 ↔ ¬ p.toRat < 1 := by
    simp only [not_lt]
    exact ⟨fun h => h.ge, fun h => le_antisymm bounded.2 h⟩
  rw [first, second]
  by_cases h0 : 0 < p.toRat <;> by_cases h1 : p.toRat < 1 <;> simp [h0, h1]

end TFNP.Polymatrix
