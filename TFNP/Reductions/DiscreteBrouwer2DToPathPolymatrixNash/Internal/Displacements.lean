import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram
import Mathlib.Tactic

/-!
# Exact fixed points force all three good sample colors

Nine samples suffice when at most two have an ill-positioned coordinate.
The exact reduction uses rational directions north, east, and southwest.
Each ill-positioned sample may contribute any vector in the unit square
centered at zero with radius one.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open RegisterProgram

structure Displacement where
  north : Rat
  east : Rat
  southwest : Rat
  noiseX : Rat
  noiseY : Rat

def Displacement.dx (d : Displacement) : Rat := d.east - d.southwest + d.noiseX

def Displacement.dy (d : Displacement) : Rat := d.north - d.southwest + d.noiseY

def Displacement.Admissible (d : Displacement) : Prop :=
  0 ≤ d.north ∧ 0 ≤ d.east ∧ 0 ≤ d.southwest ∧ 7 ≤ d.north + d.east + d.southwest ∧
    -2 ≤ d.noiseX ∧ d.noiseX ≤ 2 ∧ -2 ≤ d.noiseY ∧ d.noiseY ≤ 2

theorem Displacement.allColors (d : Displacement) (good : d.Admissible)
    (zeroX : d.dx = 0) (zeroY : d.dy = 0) :
    0 < d.north ∧ 0 < d.east ∧ 0 < d.southwest := by
  obtain ⟨n, e, s, count, xl, xu, yl, yu⟩ := good
  simp only [Displacement.dx, Displacement.dy] at zeroX zeroY
  constructor
  · by_contra! h
    linarith
  constructor
  · by_contra! h
    linarith
  · by_contra! h
    linarith

private theorem clip_fixed_low {x r : Rat} (hx : x < 1) (fixed : clip (x + r) = x) : r ≤ 0 := by
  by_contra! positive
  have high : x < clip (x+r) := lt_min (lt_of_lt_of_le (by linarith) (le_max_left ..)) hx
  linarith

private theorem clip_fixed_high {x r : Rat} (hx : 0 < x) (fixed : clip (x + r) = x) : 0 ≤ r := by
  by_contra! negative
  have low : clip (x+r) < x :=
    lt_of_le_of_lt (min_le_left ..) (max_lt (by linarith) hx)
  linarith

/-- With the thick boundary coloring, an exact fixed point is interior.
On each side use the colors permitted on that side. At corners, the
bottom band has priority, then the left band, then the outer bands. -/
theorem Displacement.interior (d : Displacement) (good : d.Admissible)
    {x y scale : Rat} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hs : 0 < scale)
    (bottom : y = 0 → d.east = 0 ∧ d.southwest = 0)
    (left : x = 0 → d.southwest = 0)
    (outer : x = 1 → d.east = 0)
    (top : y = 1 → d.north = 0)
    (fixedX : clip (x + scale * d.dx) = x) (fixedY : clip (y + scale * d.dy) = y) :
    (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) := by
  obtain ⟨n, e, s, count, xl, xu, yl, yu⟩ := good
  have xLow := fun h => nonpos_of_mul_nonpos_right (clip_fixed_low h fixedX) hs
  have xHigh := fun h => nonneg_of_mul_nonneg_right (clip_fixed_high h fixedX) hs
  have yLow := fun h => nonpos_of_mul_nonpos_right (clip_fixed_low h fixedY) hs
  have yHigh := fun h => nonneg_of_mul_nonneg_right (clip_fixed_high h fixedY) hs
  have rightX : x < 1 := by
    by_contra! h
    have eq : x = 1 := le_antisymm hx.2 h
    have dz := xHigh (by linarith)
    have absent := outer eq
    have southBound : d.southwest ≤ 2 := by unfold dx at dz; linarith
    by_cases atTop : y = 1
    · have absentN := top atTop
      linarith
    · have dz := yLow (lt_of_le_of_ne hy.2 atTop)
      unfold dy at dz
      linarith
  have bottomY : 0 < y := by
    by_contra! h
    have eq : y = 0 := le_antisymm h hy.1
    obtain ⟨absentE, absentS⟩ := bottom eq
    have dz := yLow (by linarith)
    unfold dy at dz
    linarith
  have topY : y < 1 := by
    by_contra! h
    have eq : y = 1 := le_antisymm hy.2 h
    have absent := top eq
    have dzY := yHigh bottomY
    have dzX := xLow rightX
    unfold dx at dzX
    unfold dy at dzY
    linarith
  have leftX : 0 < x := by
    by_contra! h
    have eq : x = 0 := le_antisymm h hx.1
    have absent := left eq
    have dzX := xLow rightX
    have dzY := yLow topY
    unfold dx at dzX
    unfold dy at dzY
    linarith
  exact ⟨⟨leftX, rightX⟩, ⟨bottomY, topY⟩⟩

theorem Displacement.allColors_at_fixed (d : Displacement) (good : d.Admissible)
    {x y scale : Rat} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hs : 0 < scale)
    (fixedX : clip (x + scale * d.dx) = x) (fixedY : clip (y + scale * d.dy) = y) :
    0 < d.north ∧ 0 < d.east ∧ 0 < d.southwest := by
  have dx0 := le_antisymm
    (nonpos_of_mul_nonpos_right (clip_fixed_low hx.2 fixedX) hs)
    (nonneg_of_mul_nonneg_right (clip_fixed_high hx.1 fixedX) hs)
  have dy0 := le_antisymm
    (nonpos_of_mul_nonpos_right (clip_fixed_low hy.2 fixedY) hs)
    (nonneg_of_mul_nonneg_right (clip_fixed_high hy.1 fixedY) hs)
  exact d.allColors good dx0 dy0

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
