import TFNP.Data.RationalArithmetic

/-!
# Rational probabilities

Check membership in the unit interval and read a probability by index.
-/

namespace TFNP.Polymatrix

def InUnit (p : Rat) : Prop := 0 ≤ p ∧ p ≤ 1

def Rational.probability (r : TFNP.Rational) : Bool :=
  r.valid && (r.numerator ≥ 0) && r.numerator ≤ Int.ofNat r.denominator

def probabilityAt (profile : List TFNP.Rational) (i : Nat) : TFNP.Rational :=
  profile[i]?.getD TFNP.Rational.zero

theorem Rational.probability_iff (r : TFNP.Rational) :
    Rational.probability r = true ↔ r.valid = true ∧ InUnit r.toRat := by
  by_cases hr : r.valid = true
  · have pos := ((TFNP.Rational.valid_iff r).mp hr).1
    have low : (0 ≤ r.numerator) ↔ (0 ≤ r.toRat) := by
      have h := TFNP.Rational.le_iff_of_pos (a := TFNP.Rational.zero) (b := r) (by decide) pos
      change (decide (0 * Int.ofNat r.denominator ≤ r.numerator * 1) = true) ↔ 0 ≤ r.toRat at h
      simpa only [Int.zero_mul, Int.mul_one, decide_eq_true_eq] using h
    have high : r.numerator ≤ Int.ofNat r.denominator ↔ r.toRat ≤ 1 := by
      have h := TFNP.Rational.le_iff_of_pos (a := r) (b := TFNP.Rational.one) pos (by decide)
      change (decide (r.numerator * 1 ≤ 1 * Int.ofNat r.denominator) = true) ↔ r.toRat ≤ 1 at h
      simpa only [Int.mul_one, Int.one_mul, decide_eq_true_eq] using h
    simp only [Rational.probability, hr, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      InUnit]
    exact ⟨fun h => ⟨True.intro, low.mp h.1, high.mp h.2⟩, fun h => ⟨low.mpr h.2.1, high.mpr h.2.2⟩⟩
  · simp [Rational.probability, hr]

theorem probabilityAt_unit (profile : List TFNP.Rational)
    (valid : ∀ q ∈ profile, Rational.probability q = true) (i : Nat) :
    0 < (probabilityAt profile i).denominator ∧ InUnit (probabilityAt profile i).toRat := by
  cases h : profile[i]? with
  | none =>
    change 0 < (profile[i]?.getD TFNP.Rational.zero).denominator ∧
      InUnit (profile[i]?.getD TFNP.Rational.zero).toRat
    rw [h]
    exact ⟨by decide, ⟨by decide, by decide⟩⟩
  | some q =>
    have appearance := valid q (List.mem_of_getElem? h)
    obtain ⟨qValid, qUnit⟩ := (Rational.probability_iff q).mp appearance
    simpa [probabilityAt, h] using And.intro ((TFNP.Rational.valid_iff q).mp qValid).1 qUnit

end TFNP.Polymatrix
