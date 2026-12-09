module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridStep

/-! # Directional improvement along the sides of a straight staircase -/

namespace TFNP.MeteredSubdivision

@[expose] public section

theorem straight_high_gain (height x y weight : ℚ) :
    let s : CellHeights := ⟨height,height+1,height+1,height+2⟩
    s.slopeX y*weight+s.slopeY x*(1-weight) = 1 := by
  dsimp only
  unfold CellHeights.slopeX CellHeights.slopeY blend
  ring

theorem straight_low_gain (height x y vx vy : ℚ) (motion : vx+vy ≤ -1) :
    let s : CellHeights := ⟨height,height-1,height-1,height-2⟩
    1 ≤ s.slopeX y*vx+s.slopeY x*vy := by
  dsimp only
  unfold CellHeights.slopeX CellHeights.slopeY blend
  have changeValue : ((1-y)*(height-1-height)+y*(height-2-(height-1)))*vx +
      ((1-x)*(height-1-height)+x*(height-2-(height-1)))*vy = -(vx+vy) := by ring
  rw [changeValue]
  linarith

private theorem ribbon_gain_formula (high low x t : ℚ) (jump : 3 ≤ high-low) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    1 ≤ 1+t*(high-low-3+2*t+2*x) := by
  have nonneg : 0 ≤ high-low-3+2*t+2*x := by linarith
  exact le_add_of_nonneg_right (mul_nonneg ht nonneg)

theorem above_straight_gain (high low x t : ℚ) (jump : 3 ≤ high-low) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    let s : CellHeights := ⟨high,high+1,low,low-1⟩
    1 ≤ s.slopeX t*(1-t)+s.slopeY x*(-t) := by
  calc
    1 ≤ 1+t*(high-low-3+2*t+2*x) := ribbon_gain_formula high low x t jump hx ht
    _ = _ := by unfold CellHeights.slopeX CellHeights.slopeY blend; ring

theorem below_straight_gain (high low x t : ℚ) (jump : 3 ≤ high-low) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    let s : CellHeights := ⟨low,low-1,high,high+1⟩
    1 ≤ s.slopeX t*(-(1-t))+s.slopeY x*t := by
  calc
    1 ≤ 1+t*(high-low-3+2*t+2*x) := ribbon_gain_formula high low x t jump hx ht
    _ = _ := by unfold CellHeights.slopeX CellHeights.slopeY blend; ring

end

end TFNP.MeteredSubdivision
