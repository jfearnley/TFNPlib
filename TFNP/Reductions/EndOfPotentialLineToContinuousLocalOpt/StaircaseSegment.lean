module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridSegment
public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.InteriorStep

/-! # Gain of a staircase step that may cross grid seams -/

namespace TFNP.MeteredSubdivision

public section

theorem staircaseVelocity_lipschitz (path : ℤ × ℤ → Bool) (x y a b : ℚ) :
    |(staircaseVelocity path a b).1-(staircaseVelocity path x y).1| ≤ 2*(|a-x|+|b-y|) ∧
    |(staircaseVelocity path a b).2-(staircaseVelocity path x y).2| ≤ 2*(|a-x|+|b-y|) := by
  unfold staircaseVelocity
  dsimp only
  constructor
  · simpa only [mul_one] using
      cartesianGrid_lipschitz (fun i j => (staircaseColor path (i,j)).displacement.1) 1
        (fun i j => (StaircaseColor.displacement_bound (staircaseColor path (i,j))).1) a b x y
  · simpa only [mul_one] using
      cartesianGrid_lipschitz (fun i j => (staircaseColor path (i,j)).displacement.2) 1
      (fun i j => (StaircaseColor.displacement_bound (staircaseColor path (i,j))).2) a b x y

private theorem coordinateClose (value speed l δ : ℚ) (nonneg : 0 ≤ l) (within : l ≤ δ) (slow : |speed| ≤ 1) :
    |value+l*speed-value| ≤ δ := by
  rw [show value+l*speed-value = l*speed by ring,abs_mul,abs_of_nonneg nonneg]
  exact ((mul_le_mul_of_nonneg_left slow nonneg).trans_eq (mul_one l)).trans within

theorem staircaseStep_shortSegment (side : Nat) (path : ℤ × ℤ → Bool) (x y δ bound : ℚ)
    (sidePos : 0 < side) (step : 0 ≤ δ) (short : δ ≤ 1) (nonneg : 0 ≤ bound)
    (staysInBox : let d := staircaseVelocity path x y
      ∀ t : ℚ, 0 ≤ t → t ≤ δ →
        0 ≤ x+t*d.1 ∧ x+t*d.1 ≤ side ∧ 0 ≤ y+t*d.2 ∧ y+t*d.2 ≤ side)
    (charts : let d := staircaseVelocity path x y
      ∀ i j : ℤ, ∀ t : ℚ, 0 ≤ t → t ≤ δ →
      0 ≤ i → i+1 ≤ side → 0 ≤ j → j+1 ≤ side →
      InUnitCell i (x+t*d.1) → InUnitCell j (y+t*d.2) →
      let cell := ColorTemplate.at path i j
      let heights := cell.heights (2+2*((i : ℚ)+(j : ℚ)))
      cell ∈ interiorTemplates ∧ |heights.mixed| ≤ bound ∧
        |heights.slopeX (y+t*d.2-j)|+|heights.slopeY (x+t*d.1-i)| ≤ bound) :
    let d := staircaseVelocity path x y
    δ*(1-5*bound*δ) ≤ staircaseHeight side path (x+δ*d.1) (y+δ*d.2)-staircaseHeight side path x y := by
  let d := staircaseVelocity path x y
  obtain ⟨speedX,speedY⟩ := staircaseVelocity_bound path x y
  change δ*(1-5*bound*δ) ≤ staircaseHeight side path (x+δ*d.1) (y+δ*d.2)-staircaseHeight side path x y
  apply shortGridSegment_gain (staircaseHeight side path) x y d.1 d.2 δ (1-5*bound*δ) step short speedX speedY
  intro col row l r l0 lr rδ inCol inRow outCol outRow
  let i := boxCell side col
  let j := boxCell side row
  obtain ⟨i0,iSide⟩ := boxCell_bounds side sidePos col
  obtain ⟨j0,jSide⟩ := boxCell_bounds side sidePos row
  obtain ⟨xIn0,xInSide,yIn0,yInSide⟩ := staysInBox l l0 (lr.trans rδ)
  obtain ⟨xOut0,xOutSide,yOut0,yOutSide⟩ := staysInBox r (l0.trans lr) rδ
  have inX : InUnitCell i (x+l*d.1) := inCol.in_boxCell side sidePos xIn0 xInSide
  have inY : InUnitCell j (y+l*d.2) := inRow.in_boxCell side sidePos yIn0 yInSide
  have outX : InUnitCell i (x+r*d.1) := outCol.in_boxCell side sidePos xOut0 xOutSide
  have outY : InUnitCell j (y+r*d.2) := outRow.in_boxCell side sidePos yOut0 yOutSide
  let a := x+l*d.1-i
  let b := y+l*d.2-j
  let time := r-l
  let c := ColorTemplate.at path i j
  let gap : ℚ := 2+2*((i : ℚ)+(j : ℚ))
  let s := c.heights gap
  obtain ⟨interior,mixed,slope⟩ := charts i j l l0 (lr.trans rδ) i0 iSide j0 jSide inX inY
  have ij : 0 ≤ i+j := add_nonneg i0 j0
  have level : 0 ≤ (i : ℚ)+(j : ℚ) := by exact_mod_cast ij
  have large : 2 ≤ gap := by dsimp only [gap]; linarith
  have a0 : 0 ≤ a := sub_nonneg.mpr inX.1
  have b0 : 0 ≤ b := sub_nonneg.mpr inY.1
  have a1 : a ≤ 1 := by dsimp only [a]; linarith only [inX.2]
  have b1 : b ≤ 1 := by dsimp only [b]; linarith only [inY.2]
  have xAt : (i : ℚ)+a = x+l*d.1 := by dsimp only [a]; ring
  have yAt : (j : ℚ)+b = y+l*d.2 := by dsimp only [b]; ring
  have xEnd : (i : ℚ)+(a+time*d.1) = x+r*d.1 := by dsimp only [a,time]; ring
  have yEnd : (j : ℚ)+(b+time*d.2) = y+r*d.2 := by dsimp only [b,time]; ring
  have endX0 : 0 ≤ a+time*d.1 := by linarith only [xEnd,outX.1]
  have endX1 : a+time*d.1 ≤ 1 := by linarith only [xEnd,outX.2]
  have endY0 : 0 ≤ b+time*d.2 := by linarith only [yEnd,outY.1]
  have endY1 : b+time*d.2 ≤ 1 := by linarith only [yEnd,outY.2]
  let w := staircaseVelocity path (x+l*d.1) (y+l*d.2)
  have atStart : w = (c.horizontal.interpolate a b,c.vertical.interpolate a b) := by
    dsimp only [w]
    rw [← xAt,← yAt]
    exact staircaseVelocity_on path i j a b a0 a1 b0 b1
  have rises : 1 ≤ s.slopeX b*w.1+s.slopeY a*w.2 := by
    rw [atStart]
    exact c.interior_gain interior gap a b large a0 a1 b0 b1
  have variation := staircaseVelocity_lipschitz path x y (x+l*d.1) (y+l*d.2)
  have dx := coordinateClose x d.1 l δ l0 (lr.trans rδ) speedX
  have dy := coordinateClose y d.2 l δ l0 (lr.trans rδ) speedY
  have closeX : |w.1-d.1| ≤ 4*δ := by linarith only [variation.1,dx,dy]
  have closeY : |w.2-d.2| ≤ 4*δ := by linarith only [variation.2,dx,dy]
  have time0 : 0 ≤ time := sub_nonneg.mpr lr
  have timeLe : time ≤ δ := by dsimp only [time]; linarith
  have loss := s.step_gain_with_error a b w.1 w.2 d.1 d.2 time 1 bound (4*δ)
    time0 speedX speedY mixed rises closeX closeY
  have slopes : |s.slopeX b|+|s.slopeY a| ≤ bound := slope
  have slopeLoss := mul_le_mul_of_nonneg_right slopes (by positivity : 0 ≤ 4*δ)
  have tangentLoss := mul_le_mul_of_nonneg_left slopeLoss time0
  have bendLoss := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left timeLe time0) nonneg
  rw [← xAt,← yAt,← xEnd,← yEnd,
    staircaseHeight_on side path i j _ _ endX0 endX1 endY0 endY1,
    staircaseHeight_on side path i j a b a0 a1 b0 b1,add_sub_add_left_eq_sub]
  change time*(1-5*bound*δ) ≤ s.interpolate (a+time*d.1) (b+time*d.2)-s.interpolate a b
  nlinarith only [loss,tangentLoss,bendLoss]

end

end TFNP.MeteredSubdivision
