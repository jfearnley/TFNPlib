module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridLipschitz

/-! # Exact potential change for one step within a grid cell -/

namespace TFNP.MeteredSubdivision

@[expose] public section

structure CellHeights where
  bottomLeft : ℚ
  bottomRight : ℚ
  topLeft : ℚ
  topRight : ℚ

def CellHeights.interpolate (s : CellHeights) (x y : ℚ) : ℚ :=
  blend (blend s.bottomLeft s.topLeft y) (blend s.bottomRight s.topRight y) x

def CellHeights.slopeX (s : CellHeights) (y : ℚ) : ℚ :=
  blend (s.bottomRight-s.bottomLeft) (s.topRight-s.topLeft) y

def CellHeights.slopeY (s : CellHeights) (x : ℚ) : ℚ :=
  blend (s.topLeft-s.bottomLeft) (s.topRight-s.bottomRight) x

def CellHeights.mixed (s : CellHeights) : ℚ := s.topRight-s.bottomRight-s.topLeft+s.bottomLeft

def CellHeights.shift (s : CellHeights) (offset : ℚ) : CellHeights :=
  ⟨offset+s.bottomLeft,offset+s.bottomRight,offset+s.topLeft,offset+s.topRight⟩

theorem CellHeights.interpolate_shift (s : CellHeights) (offset x y : ℚ) :
    (s.shift offset).interpolate x y = offset+s.interpolate x y := by
  unfold shift interpolate blend
  ring

theorem CellHeights.step_difference (s : CellHeights) (x y dx dy : ℚ) :
    s.interpolate (x+dx) (y+dy)-s.interpolate x y =
      s.slopeX y*dx+s.slopeY x*dy+s.mixed*dx*dy := by
  unfold interpolate slopeX slopeY mixed blend
  ring

theorem CellHeights.step_gain (s : CellHeights) (x y vx vy δ gain curvature : ℚ)
    (step : 0 ≤ δ) (speedX : |vx| ≤ 1) (speedY : |vy| ≤ 1) (mixedBound : |s.mixed| ≤ curvature)
    (rises : gain ≤ s.slopeX y*vx+s.slopeY x*vy) :
    δ*gain-δ^2*curvature ≤ s.interpolate (x+δ*vx) (y+δ*vy)-s.interpolate x y := by
  have nonneg := (abs_nonneg s.mixed).trans mixedBound
  have second : |s.mixed*vx*vy| ≤ curvature := by
    rw [abs_mul,abs_mul]
    calc
      |s.mixed| * |vx| * |vy| ≤ curvature*1*1 := by
        exact mul_le_mul (mul_le_mul mixedBound speedX (abs_nonneg _) nonneg)
          speedY (abs_nonneg _) (mul_nonneg nonneg zero_le_one)
      _ = curvature := by ring
  have lower : -(δ^2*curvature) ≤ δ^2*(s.mixed*vx*vy) := by
    have low : -curvature ≤ s.mixed*vx*vy := (abs_le.mp second).1
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left low (sq_nonneg δ)
  have first := mul_le_mul_of_nonneg_left rises step
  rw [step_difference]
  calc
    δ*gain-δ^2*curvature ≤ δ*(s.slopeX y*vx+s.slopeY x*vy)+δ^2*(s.mixed*vx*vy) := by
      rw [sub_eq_add_neg]
      exact add_le_add first lower
    _ = s.slopeX y*(δ*vx)+s.slopeY x*(δ*vy)+s.mixed*(δ*vx)*(δ*vy) := by ring

/-- When a step crosses a grid seam, continue in the direction selected at
its starting point. The change in direction within the next cell costs at
most the slope bound times the error in each coordinate. -/
theorem CellHeights.step_gain_with_error (s : CellHeights) (x y wx wy vx vy δ gain curvature error : ℚ)
    (step : 0 ≤ δ) (speedX : |vx| ≤ 1) (speedY : |vy| ≤ 1) (mixedBound : |s.mixed| ≤ curvature)
    (rises : gain ≤ s.slopeX y*wx+s.slopeY x*wy) (closeX : |wx-vx| ≤ error) (closeY : |wy-vy| ≤ error) :
    δ*(gain-(|s.slopeX y|+|s.slopeY x|)*error)-δ^2*curvature ≤
      s.interpolate (x+δ*vx) (y+δ*vy)-s.interpolate x y := by
  apply s.step_gain x y vx vy δ _ curvature step speedX speedY mixedBound
  have upper (p a b : ℚ) (close : |a-b| ≤ error) : p*(a-b) ≤ |p| * error := by
    calc
      p*(a-b) ≤ |p*(a-b)| := le_abs_self _
      _ = |p| * |a-b| := abs_mul ..
      _ ≤ |p| * error := mul_le_mul_of_nonneg_left close (abs_nonneg _)
  have horizontal := upper (s.slopeX y) wx vx closeX
  have vertical := upper (s.slopeY x) wy vy closeY
  nlinarith only [horizontal,vertical,rises]

end

end TFNP.MeteredSubdivision
