import TFNPStaged.ContinuousLocalOpt

namespace TFNP.ContinuousLocalOpt

open PTime.Encoding
open RationalCircuit (Circuit)

/-! ## Submitted traces coincide with exact evaluation -/

theorem checkPotential_exact {x : InstanceData} {p : RationalPoint} {values : List Rational}
    (h : checkPotential x p values = true) : values = x.potential.evaluate p.coordinates :=
  RationalCircuit.checkTrace_unique h

theorem checkUpdate_exact {x : InstanceData} {p : RationalPoint} {values : List Rational}
    (h : checkUpdate x p values = true) : values = x.update.evaluate p.coordinates :=
  RationalCircuit.checkTrace_unique h

theorem inUnit_iff (r : Rational) :
    inUnit r = true ↔ r.valid = true ∧ 0 ≤ r.toRat ∧ r.toRat ≤ 1 := by
  by_cases valid : r.valid = true
  · have pos := ((Rational.valid_iff r).mp valid).1
    simp only [inUnit, Bool.and_eq_true, valid, true_and,
      Rational.le_iff_of_pos (a := Rational.zero) (by decide) pos,
      Rational.le_iff_of_pos (b := Rational.one) pos (by decide), Rational.toRat_zero,
      Rational.toRat_one]
  · simp [inUnit, valid]

theorem clamp_valid {r : Rational} (valid : r.valid = true) : (clamp r).valid = true := by
  unfold clamp
  split
  · simp [Rational.valid_iff, Rational.zero]
  · split
    · simp [Rational.valid_iff, Rational.one]
    · exact valid

theorem clamp_eq {r : Rational} (pos : 0 < r.denominator) :
    (clamp r).toRat = max 0 (min 1 r.toRat) := by
  unfold clamp
  split
  · rename_i low
    have lo := (Rational.le_iff_of_pos (a := r) (b := Rational.zero) pos (by decide)).mp low
    have h : r.toRat ≤ 0 := by simpa only [Rational.toRat_zero] using lo
    simp [min_eq_right (h.trans (by norm_num : (0 : Rat) ≤ 1)), max_eq_left h]
  · rename_i lower
    have low : 0 < r.toRat := lt_of_not_ge fun h =>
      lower ((Rational.le_iff_of_pos (a := r) (b := Rational.zero) pos (by decide)).mpr h)
    split
    · rename_i upper
      have hi := (Rational.le_iff_of_pos (a := Rational.one) (b := r) (by decide) pos).mp upper
      have h : 1 ≤ r.toRat := by simpa only [Rational.toRat_one] using hi
      simp [min_eq_left h]
    · rename_i upper
      have high : r.toRat < 1 := lt_of_not_ge fun h =>
        upper ((Rational.le_iff_of_pos (a := Rational.one) (b := r) (by decide) pos).mpr h)
      simp [min_eq_right high.le, max_eq_right low.le]

theorem RationalPoint.inCube_sound {p : RationalPoint} (h : p.inCube = true) :
    InCube p.toPoint := by
  simp only [RationalPoint.inCube, Bool.and_eq_true, inUnit_iff] at h
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases cases with ix | iy | iz
  · simpa only [RationalPoint.toPoint, ix, ↓reduceIte] using h.1.1.2
  · simpa only [RationalPoint.toPoint, iy, one_ne_zero, ↓reduceIte] using h.1.2.2
  · simpa [RationalPoint.toPoint, iz] using h.2.2

def RationalPoint.positiveDenominators (p : RationalPoint) : Prop :=
  0 < p.x.denominator ∧ 0 < p.y.denominator ∧ 0 < p.z.denominator

theorem RationalPoint.inCube_positive {p : RationalPoint} (h : p.inCube = true) :
    p.positiveDenominators := by
  simp only [RationalPoint.inCube, Bool.and_eq_true, inUnit_iff] at h
  exact ⟨((Rational.valid_iff p.x).mp h.1.1.1).1,
    ((Rational.valid_iff p.y).mp h.1.2.1).1, ((Rational.valid_iff p.z).mp h.2.1).1⟩

theorem squaredDistanceRaw_correct {p q : RationalPoint} (hp : p.positiveDenominators)
    (hq : q.positiveDenominators) :
    0 < (squaredDistanceRaw p q).denominator ∧
      (squaredDistanceRaw p q).toRat = squaredDistance p.toPoint q.toPoint := by
  have px := Rational.subRaw_pos hp.1 hq.1
  have py := Rational.subRaw_pos hp.2.1 hq.2.1
  have pz := Rational.subRaw_pos hp.2.2 hq.2.2
  have t1 := Rational.mulRaw_pos px px
  have t2 := Rational.mulRaw_pos py py
  have t3 := Rational.mulRaw_pos pz pz
  have together := Rational.addRaw_pos t1 t2
  refine ⟨Rational.addRaw_pos together t3, ?_⟩
  simp only [squaredDistanceRaw, squareRaw, Rational.addRaw_toRat together t3,
    Rational.addRaw_toRat t1 t2, Rational.mulRaw_toRat, Rational.subRaw_toRat hp.1 hq.1,
    Rational.subRaw_toRat hp.2.1 hq.2.1, Rational.subRaw_toRat hp.2.2 hq.2.2]
  simp [squaredDistance, RationalPoint.toPoint, pow_two]

end TFNP.ContinuousLocalOpt
