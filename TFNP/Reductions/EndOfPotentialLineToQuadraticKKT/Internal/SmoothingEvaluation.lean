import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SmoothedHeight
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AveragedDirection

/-!
# Local evaluation of the smoothed height and gradient

Expand each tent integral by its unit-cell slices. Interchanging the
finite sums gives an average over at most four chart midpoints, with
the same weights for the height and both gradient components.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open MeteredSubdivision
open scoped BigOperators

private theorem sum_comm_list {α β : Type} (sites : Finset α) (slices : List β) (f : α → β → Rat) :
    (∑ i ∈ sites, (slices.map (f i)).sum) =
      (slices.map fun s => ∑ i ∈ sites, f i s).sum := by
  induction slices with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem weighted_tensor_sum (xs ys : Finset Int) (sx sy : List Slice)
    (height : Int × Int → Rat) (tx ty : Slice → Int → Rat) (width : Rat) :
    (∑ i ∈ xs, ∑ j ∈ ys, height (i,j) *
      ((sx.map fun s => s.width*tx s i).sum/width) *
      ((sy.map fun s => s.width*ty s j).sum/width)) =
      rectangleAverage (fun a b => ∑ i ∈ xs, ∑ j ∈ ys, height (i,j)*tx a i*ty b j)
        sx sy (width*width) := by
  unfold rectangleAverage
  have terms (i j : Int) :
      height (i,j)*((sx.map fun s => s.width*tx s i).sum/width)*
        ((sy.map fun s => s.width*ty s j).sum/width) =
      ((sx.map fun a => (sy.map fun b => a.width*b.width*(height (i,j)*tx a i*ty b j)).sum).sum)/
        (width*width) := by
    have mul (a b : Slice) :
        a.width*b.width*(height (i,j)*tx a i*ty b j) =
          (height (i,j)*(a.width*tx a i))*(b.width*ty b j) := by ring
    simp only [mul,List.sum_map_mul_left,List.sum_map_mul_right]
    ring
  simp only [terms]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  congr 1
  have inner (i : Int) :
      (∑ j ∈ ys, (sx.map fun a =>
        (sy.map fun b => a.width*b.width*(height (i,j)*tx a i*ty b j)).sum).sum) =
        (sx.map fun a => (sy.map fun b =>
          a.width*b.width*(∑ j ∈ ys, height (i,j)*tx a i*ty b j)).sum).sum := by
    rw [sum_comm_list]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [sum_comm_list]
    simp only [Finset.mul_sum]
  simp only [inner]
  rw [sum_comm_list]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [sum_comm_list]
  simp only [Finset.mul_sum]

noncomputable def sliceTensor (xs ys : Finset Int) (height : Int × Int → Rat)
    (tx ty : Slice → Int → Rat) (a b : Slice) : Rat :=
  ∑ i ∈ xs, ∑ j ∈ ys, height (i,j)*tx a i*ty b j

theorem smoothedHeight_eq_slice_average (xs ys : Finset Int) (height : Int × Int → Rat)
    (r x y : Rat) (positive : 0 < r) (small : 2*r ≤ 1) :
    smoothedHeight (xs ×ˢ ys) height r x y =
      rectangleAverage (sliceTensor xs ys height Slice.tentValue Slice.tentValue)
        (slices (x-r) (x+r)) (slices (y-r) (y+r)) (2*r*(2*r)) := by
  unfold smoothedHeight
  rw [Finset.sum_product]
  simp only [(averagedTent_slice_sum r _ _ positive small).1]
  exact weighted_tensor_sum xs ys _ _ height Slice.tentValue Slice.tentValue _

theorem smoothedGradient_eq_slice_average (xs ys : Finset Int) (height : Int × Int → Rat)
    (r x y : Rat) (positive : 0 < r) (small : 2*r ≤ 1) :
    smoothedGradient (xs ×ˢ ys) height r x y =
      (rectangleAverage (sliceTensor xs ys height Slice.tentSlope Slice.tentValue)
        (slices (x-r) (x+r)) (slices (y-r) (y+r)) (2*r*(2*r)),
       rectangleAverage (sliceTensor xs ys height Slice.tentValue Slice.tentSlope)
        (slices (x-r) (x+r)) (slices (y-r) (y+r)) (2*r*(2*r))) := by
  unfold smoothedGradient
  rw [Finset.sum_product,Finset.sum_product]
  simp only [(averagedTent_slice_sum r _ _ positive small).1,
    (averagedTent_slice_sum r _ _ positive small).2]
  exact Prod.ext (weighted_tensor_sum xs ys _ _ height Slice.tentSlope Slice.tentValue _)
    (weighted_tensor_sum xs ys _ _ height Slice.tentValue Slice.tentSlope _)

end TFNP.QuadraticKKT.StaircaseSmoothing
