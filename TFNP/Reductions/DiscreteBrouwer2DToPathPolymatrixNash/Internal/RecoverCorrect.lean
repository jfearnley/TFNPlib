import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RecoverProgram
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickRecovery
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Sampling

/-! # The recovery program decodes the cell containing the first sample -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open Caterpillar Polymatrix

private theorem floorTicks_one {q : Rational} (nonneg : 0 ≤ q.numerator) :
    GridRounding.floorTicks 1 q = ⌊q.toRat⌋₊ := by
  have numI : (q.numerator.natAbs : Int) = q.numerator := Int.natAbs_of_nonneg nonneg
  have num : (q.numerator : Rat) = (q.numerator.natAbs : Rat) := by
    rw [← Int.cast_natCast, numI]
  rw [GridRounding.floorTicks, one_mul, Rational.toRat_eq_div, num, Rat.natFloor_natCast_div_natCast]

theorem firstSampleCell_eq (side : Nat) (hside : 1 ≤ side) (prob : Rational)
    (den : 0 < prob.denominator) (nonneg : 0 ≤ prob.toRat) :
    firstSampleCell side prob = ⌊Sampling.sample (((side : Rat) - 1) * (10 * prob.toRat)) 0⌋₊ := by
  let q : Rational := prob.mulRaw ⟨Int.ofNat (10 * (side - 1)), 1⟩
  let point := q.addRaw ⟨1, 20⟩
  have denQ : 0 < q.denominator := Rational.mulRaw_pos den Nat.zero_lt_one
  have denP : 0 < point.denominator := Rational.addRaw_pos denQ (by decide)
  have sub : ((side-1 : Nat) : Rat) = (side : Rat)-1 := by rw [Nat.cast_sub hside, Nat.cast_one]
  have factor : (⟨Int.ofNat (10 * (side-1)), 1⟩ : Rational).toRat = 10 * ((side : Rat)-1) := by
    rw [Rational.toRat_eq_div]
    simp [Nat.cast_mul, sub]
  have valueQ : q.toRat = prob.toRat * (10*((side : Rat)-1)) := by
    rw [show q = prob.mulRaw _ from rfl, Rational.mulRaw_toRat, factor]
  have offset : (⟨1, 20⟩ : Rational).toRat = 1/20 := by norm_num [Rational.toRat_eq_div]
  have eval : point.toRat = Sampling.sample (((side : Rat)-1) * (10 * prob.toRat)) 0 := by
    rw [show point = q.addRaw ⟨1, 20⟩ from rfl, Rational.addRaw_toRat denQ (by decide), valueQ, offset]
    simp [Sampling.sample]
    ring
  have pointNonneg : 0 ≤ point.toRat := by
    rw [eval, Sampling.sample]
    have n : (1 : Rat) ≤ side := by exact_mod_cast hside
    positivity
  have numerator : 0 ≤ point.numerator := by
    rw [Rational.toRat_eq_div] at pointNonneg
    have denCast : (0 : Rat) < point.denominator := by exact_mod_cast denP
    by_contra! neg
    have negCast : (point.numerator : Rat) < 0 := by exact_mod_cast neg
    exact (not_lt_of_ge pointNonneg) (div_neg_of_neg_of_pos negCast denCast)
  change GridRounding.floorTicks 1 point = _
  rw [floorTicks_one numerator, eval]

theorem recover_of_tricolored (g : DiscreteBrouwer2D.Instance) (profile : Profile)
    (h : g.valid = true)
    (colors : DiscreteBrouwer2D.hasAllColors (ThickGrid.squareColors g
      (firstSampleCell (4 * ThickGrid.side g) (spineRaw (profile, 1, 1)))
      (firstSampleCell (4 * ThickGrid.side g) (spineRaw (profile, 1, 3)))) = true) :
    DiscreteBrouwer2D.IsSolution g (recover (g, profile)) := by
  simp only [recover, h, ↓reduceIte]
  exact ThickGrid.square_accepted _ h _ _ colors

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
