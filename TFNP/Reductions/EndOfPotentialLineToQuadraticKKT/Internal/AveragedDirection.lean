import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AveragingSlices

/-!
# The direction of ascent survives averaging across chart seams

For a fixed normalized staircase point, average the slopes of the
nearby charts over its smoothing rectangle. Every constituent chart
uses the same ascent direction, so the averaged gradient does too.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

noncomputable def averageGradient (path : Int × Int → Bool) (xLo xHi yLo yHi : Rat) : Rat × Rat :=
  let xs := slices xLo xHi
  let ys := slices yLo yHi
  let area := (xHi-xLo)*(yHi-yLo)
  let atMid := fun (x y : Slice) => chartGradient path x.cell y.cell x.midpoint y.midpoint
  (rectangleAverage (fun x y => (atMid x y).1) xs ys area,
    rectangleAverage (fun x y => (atMid x y).2) xs ys area)

theorem rectangleAverage_linear (f g : Slice → Slice → Rat) (xs ys : List Slice) (a b area : Rat) :
    rectangleAverage (fun x y => f x y*a+g x y*b) xs ys area =
      rectangleAverage f xs ys area*a+rectangleAverage g xs ys area*b := by
  have row (x : Slice) :
      (ys.map (fun y => x.width*y.width*(f x y*a+g x y*b))).sum =
        (ys.map (fun y => x.width*y.width*f x y)).sum*a+
          (ys.map (fun y => x.width*y.width*g x y)).sum*b := by
    have eq (y : Slice) : x.width*y.width*(f x y*a+g x y*b) =
        x.width*y.width*f x y*a+x.width*y.width*g x y*b := by ring
    simp only [eq,List.sum_map_add,List.sum_map_mul_right]
  unfold rectangleAverage
  simp only [row,List.sum_map_add,List.sum_map_mul_right]
  ring

theorem averageGradient_reference_gain (source : EndOfPotentialLine.Instance)
    (valid : source.valid = true) (ready : checkMeteredSource source = none)
    (xLo xHi yLo yHi refX refY recoverX : Rat)
    (xPos : xLo < xHi) (xSmall : xHi-xLo ≤ 1) (yPos : yLo < yHi) (ySmall : yHi-yLo ≤ 1)
    (xLo0 : 0 ≤ xLo) (xHiSide : xHi ≤ staircaseSide source)
    (yLo0 : 0 ≤ yLo) (yHiSide : yHi ≤ staircaseSide source)
    (near : ∀ x, xLo ≤ x → x ≤ xHi → |x-recoverX| ≤ 1)
    (nearReference : ∀ x y, xLo ≤ x → x ≤ xHi → yLo ≤ y → y ≤ yHi →
      2*(|x-refX|+|y-refY|)*staircaseChartBound (staircaseSide source) ≤ 1/2)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint source recoverX = some answer ∧
      EndOfPotentialLine.IsSolution source answer) :
    let gradient := averageGradient (staircasePicture source) xLo xHi yLo yHi
    let d := staircaseVelocity (staircasePicture source) refX refY
    1/2 ≤ gradient.1*d.1+gradient.2*d.2 := by
  let path := staircasePicture source
  let d := staircaseVelocity path refX refY
  let atMid := fun (x y : Slice) => chartGradient path x.cell y.cell x.midpoint y.midpoint
  let f := fun (x y : Slice) => (atMid x y).1*d.1+(atMid x y).2*d.2
  have gains (x : Slice) (hx : x ∈ slices xLo xHi) (y : Slice) (hy : y ∈ slices yLo yHi) :
      1/2 ≤ f x y := by
    have xSlice := slices_in_interval xLo xHi xPos xSmall x hx
    have ySlice := slices_in_interval yLo yHi yPos ySmall y hy
    have xCell := xSlice.cell_in_grid xLo0 xHiSide
    have yCell := ySlice.cell_in_grid yLo0 yHiSide
    have xMid := xSlice.midpoint_in_interval
    have yMid := ySlice.midpoint_in_interval
    exact chartGradient_reference_gain source valid ready x.cell y.cell xCell.1 yCell.1 xCell.2 yCell.2
      x.midpoint y.midpoint refX refY recoverX xSlice.midpoint_in_cell ySlice.midpoint_in_cell
      (near _ xMid.1 xMid.2) (nearReference _ _ xMid.1 xMid.2 yMid.1 yMid.2) noAnswer
  have gain := rectangleAverage_ge f xLo xHi yLo yHi (1/2) xPos xSmall yPos ySmall gains
  unfold f at gain
  rw [rectangleAverage_linear] at gain
  exact gain

end TFNP.QuadraticKKT.StaircaseSmoothing
