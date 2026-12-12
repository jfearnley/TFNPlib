import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseInteriorRecovery
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSide

/-!
# A common direction for nearby staircase charts

Away from a recoverable endpoint, the gradient of each nearby chart
has positive inner product with the velocity at a fixed reference
point. This lets averaging across seams preserve a direction of ascent.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

noncomputable def chartGradient (path : Int × Int → Bool) (i j : Int) (x y : Rat) : Rat × Rat :=
  let h := (ColorTemplate.at path i j).heights (2+2*((i : Rat)+(j : Rat)))
  (h.slopeX (y-j),h.slopeY (x-i))

private theorem endpoint_of_irregular_cell (source : EndOfPotentialLine.Instance)
    (valid : source.valid = true) (ready : checkMeteredSource source = none)
    (i j : Int) (i0 : 0 ≤ i) (j0 : 0 ≤ j) (px x : Rat) (cell : InUnitCell i x)
    (near : |x-px| ≤ 1) (irregular : ColorTemplate.at (staircasePicture source) i j ∉ interiorTemplates) :
    ∃ answer, decodeStaircaseEndpoint source px = some answer ∧ EndOfPotentialLine.IsSolution source answer := by
  rcases staircase_neighborhood source valid ready i j i0 j0 with regular | ⟨address,v,_,read,location,accepted⟩
  · exact False.elim (irregular regular)
  have left : (i : Rat)-2 ≤ 32*(address : Rat) := by exact_mod_cast location.1
  have right : 32*(address : Rat) ≤ (i : Rat)+4 := by exact_mod_cast location.2.1
  obtain ⟨back,forward⟩ := abs_le.mp near
  obtain ⟨cellLo, cellHi⟩ := cell
  have close : |px-32*(address : Rat)| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [cellLo,forward,right],by linarith only [cellHi,back,left]⟩
  refine ⟨readIncreasingEndpoint source (vertexWires v.val),?_,accepted⟩
  unfold decodeStaircaseEndpoint
  rw [nearestStaircaseAddress_correct px address close,← readWireAddress_val,read]
  rfl

theorem chartGradient_velocity_gain (source : EndOfPotentialLine.Instance)
    (valid : source.valid = true) (ready : checkMeteredSource source = none)
    (i j : Int) (i0 : 0 ≤ i) (j0 : 0 ≤ j) (x y recoveryX : Rat)
    (cellX : InUnitCell i x) (cellY : InUnitCell j y) (near : |x-recoveryX| ≤ 1)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint source recoveryX = some answer ∧
      EndOfPotentialLine.IsSolution source answer) :
    let gradient := chartGradient (staircasePicture source) i j x y
    let velocity := staircaseVelocity (staircasePicture source) x y
    1 ≤ gradient.1*velocity.1+gradient.2*velocity.2 := by
  let path := staircasePicture source
  let a := x-i
  let b := y-j
  have a0 : 0 ≤ a := sub_nonneg.mpr cellX.1
  have a1 : a ≤ 1 := by dsimp only [a]; linarith only [cellX.2]
  have b0 : 0 ≤ b := sub_nonneg.mpr cellY.1
  have b1 : b ≤ 1 := by dsimp only [b]; linarith only [cellY.2]
  have xEq : (i : Rat)+a = x := by dsimp only [a]; ring
  have yEq : (j : Rat)+b = y := by dsimp only [b]; ring
  have regular : ColorTemplate.at path i j ∈ interiorTemplates := by
    by_contra irregular
    exact noAnswer (endpoint_of_irregular_cell source valid ready i j i0 j0 recoveryX x cellX near irregular)
  have loI : 0 ≤ (i : Rat) := by exact_mod_cast i0
  have loJ : 0 ≤ (j : Rat) := by exact_mod_cast j0
  have gain := ColorTemplate.interior_gain _ regular (2+2*((i : Rat)+(j : Rat))) a b
    (by linarith only [loI,loJ]) a0 a1 b0 b1
  have velocity := staircaseVelocity_on path i j a b a0 a1 b0 b1
  rw [xEq,yEq] at velocity
  change 1 ≤ (chartGradient path i j x y).1*(staircaseVelocity path x y).1 +
    (chartGradient path i j x y).2*(staircaseVelocity path x y).2
  rw [velocity]
  exact gain

/-- The same reference velocity works on every nearby chart, even when
the averaging interval crosses a grid seam. -/
theorem chartGradient_reference_gain (source : EndOfPotentialLine.Instance)
    (valid : source.valid = true) (ready : checkMeteredSource source = none)
    (i j : Int) (i0 : 0 ≤ i) (j0 : 0 ≤ j) (i1 : i+1 ≤ staircaseSide source) (j1 : j+1 ≤ staircaseSide source)
    (x y referenceX referenceY recoveryX : Rat) (cellX : InUnitCell i x) (cellY : InUnitCell j y)
    (near : |x-recoveryX| ≤ 1)
    (radius : 2*(|x-referenceX|+|y-referenceY|)*staircaseChartBound (staircaseSide source) ≤ 1/2)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint source recoveryX = some answer ∧
      EndOfPotentialLine.IsSolution source answer) :
    let gradient := chartGradient (staircasePicture source) i j x y
    let direction := staircaseVelocity (staircasePicture source) referenceX referenceY
    1/2 ≤ gradient.1*direction.1+gradient.2*direction.2 := by
  let path := staircasePicture source
  let g := chartGradient path i j x y
  let d := staircaseVelocity path referenceX referenceY
  let v := staircaseVelocity path x y
  let drift := 2*(|x-referenceX|+|y-referenceY|)
  have gain : 1 ≤ g.1*v.1+g.2*v.2 :=
    chartGradient_velocity_gain source valid ready i j i0 j0 x y recoveryX cellX cellY near noAnswer
  have chartBound := (staircaseChartBounds (staircaseSide source) path i j (x-i) (y-j) i0 i1 j0 j1
    (sub_nonneg.mpr cellX.1) (by linarith only [cellX.2])
    (sub_nonneg.mpr cellY.1) (by linarith only [cellY.2])).2
  change |g.1|+|g.2| ≤ staircaseChartBound (staircaseSide source) at chartBound
  obtain ⟨xBound,yBound⟩ := staircaseVelocity_lipschitz path referenceX referenceY x y
  have errorCoord (grad a b : Rat) (bound : |a-b| ≤ drift) :
      grad*(a-b) ≤ |grad| * drift := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bound (abs_nonneg grad)
  have error := add_le_add (errorCoord g.1 v.1 d.1 xBound) (errorCoord g.2 v.2 d.2 yBound)
  have driftNonneg : 0 ≤ drift := by dsimp only [drift]; positivity
  have errors := mul_le_mul_of_nonneg_right chartBound driftNonneg
  change 1/2 ≤ g.1*d.1+g.2*d.2
  change drift*staircaseChartBound (staircaseSide source) ≤ 1/2 at radius
  nlinarith only [gain,error,errors,radius]

end TFNP.QuadraticKKT.StaircaseSmoothing
