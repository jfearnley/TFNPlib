import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SmoothingEvaluation

/-!
# Staircase samples for the mesa construction

A smoothed sample uses at most four unit cells. The value and both
components of the derivative are computed from the four heights of
each cell and then averaged.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open MeteredSubdivision
open scoped BigOperators

def staircaseSites (side : Nat) : Finset Int := Finset.Icc 0 (side : Int)

noncomputable def heightSample (side : Nat) (path : Int × Int → Bool) (p : Int × Int) : Rat :=
  (staircaseColor path p).height side p

noncomputable def cellSamples (height : Int × Int → Rat) (i j : Int) : CellHeights :=
  ⟨height (i,j),height (i+1,j),height (i,j+1),height (i+1,j+1)⟩

private theorem sum_endpoints (sites : Finset Int) (site : Int) (f : Int → Rat)
    (left : site ∈ sites) (right : site+1 ∈ sites)
    (vanishes : ∀ i, i ≠ site → i ≠ site+1 → f i = 0) :
    ∑ i ∈ sites, f i = f site+f (site+1) := by
  have selection : ({site,site+1} : Finset Int) ⊆ sites := by
    intro i member
    rcases Finset.mem_insert.mp member with rfl | rest
    · exact left
    · exact (Finset.mem_singleton.mp rest).symm ▸ right
  have equal := Finset.sum_subset selection (f := f) (fun i _ absent => by
    apply vanishes <;> intro eq <;> subst i <;> exact absent (by simp))
  rw [← equal,Finset.sum_pair (by omega : site ≠ site+1)]

private theorem sliceTensor_expand (xs ys : Finset Int) (height : Int × Int → Rat)
    (tx ty : Slice → Int → Rat) (a b : Slice)
    (left : a.cell ∈ xs) (right : a.cell+1 ∈ xs) (bottom : b.cell ∈ ys) (top : b.cell+1 ∈ ys)
    (xSupport : ∀ i, i ≠ a.cell → i ≠ a.cell+1 → tx a i = 0)
    (ySupport : ∀ j, j ≠ b.cell → j ≠ b.cell+1 → ty b j = 0) :
    sliceTensor xs ys height tx ty a b =
      (height (a.cell,b.cell)*ty b b.cell+height (a.cell,b.cell+1)*ty b (b.cell+1))*tx a a.cell +
      (height (a.cell+1,b.cell)*ty b b.cell+height (a.cell+1,b.cell+1)*ty b (b.cell+1))*tx a (a.cell+1) := by
  unfold sliceTensor
  rw [sum_endpoints xs a.cell _ left right (fun i h h' => by simp [xSupport i h h'])]
  have row (i : Int) :
      (∑ j ∈ ys, height (i,j)*tx a i*ty b j) =
        (height (i,b.cell)*ty b b.cell+height (i,b.cell+1)*ty b (b.cell+1))*tx a i := by
    rw [sum_endpoints ys b.cell _ bottom top (fun j h h' => by simp [ySupport j h h'])]
    ring
  rw [row,row]

private theorem tentValue_support (s : Slice) (j : Int) (h : j ≠ s.cell) (h' : j ≠ s.cell+1) :
    s.tentValue j = 0 := by simp [Slice.tentValue,h,h']

private theorem tentSlope_support (s : Slice) (j : Int) (h : j ≠ s.cell) (h' : j ≠ s.cell+1) :
    s.tentSlope j = 0 := by simp [Slice.tentSlope,h,h']

private theorem site_endpoints {side : Nat} {s : Slice} (h : 0 ≤ s.cell ∧ s.cell+1 ≤ side) :
    s.cell ∈ staircaseSites side ∧ s.cell+1 ∈ staircaseSites side := by
  simp only [staircaseSites,Finset.mem_Icc]
  omega

theorem sliceTensor_height (side : Nat) (height : Int × Int → Rat) (a b : Slice)
    (xGrid : 0 ≤ a.cell ∧ a.cell+1 ≤ side) (yGrid : 0 ≤ b.cell ∧ b.cell+1 ≤ side) :
    sliceTensor (staircaseSites side) (staircaseSites side) height Slice.tentValue Slice.tentValue a b =
      (cellSamples height a.cell b.cell).interpolate (a.midpoint-a.cell) (b.midpoint-b.cell) := by
  obtain ⟨left,right⟩ := site_endpoints xGrid
  obtain ⟨bottom,top⟩ := site_endpoints yGrid
  rw [sliceTensor_expand _ _ _ _ _ _ _ left right bottom top (tentValue_support a) (tentValue_support b)]
  simp only [Slice.tentValue,cellSamples,CellHeights.interpolate,blend]
  have h (s : Slice) : s.cell+1 ≠ s.cell := by omega
  simp only [h,↓reduceIte]
  ring

theorem sliceTensor_gradient (side : Nat) (height : Int × Int → Rat) (a b : Slice)
    (xGrid : 0 ≤ a.cell ∧ a.cell+1 ≤ side) (yGrid : 0 ≤ b.cell ∧ b.cell+1 ≤ side) :
    (sliceTensor (staircaseSites side) (staircaseSites side) height Slice.tentSlope Slice.tentValue a b,
      sliceTensor (staircaseSites side) (staircaseSites side) height Slice.tentValue Slice.tentSlope a b) =
      ((cellSamples height a.cell b.cell).slopeX (b.midpoint-b.cell),
       (cellSamples height a.cell b.cell).slopeY (a.midpoint-a.cell)) := by
  obtain ⟨left,right⟩ := site_endpoints xGrid
  obtain ⟨bottom,top⟩ := site_endpoints yGrid
  rw [sliceTensor_expand _ _ _ _ _ _ _ left right bottom top (tentSlope_support a) (tentValue_support b),
    sliceTensor_expand _ _ _ _ _ _ _ left right bottom top (tentValue_support a) (tentSlope_support b)]
  have h (s : Slice) : s.cell+1 ≠ s.cell := by omega
  apply Prod.ext <;>
    simp only [Slice.tentValue,Slice.tentSlope,cellSamples,CellHeights.slopeX,CellHeights.slopeY,blend,h,↓reduceIte] <;>
    ring

theorem rectangleAverage_congr {f g : Slice → Slice → Rat} {xs ys : List Slice} {area : Rat}
    (eq : ∀ x ∈ xs, ∀ y ∈ ys, f x y = g x y) :
    rectangleAverage f xs ys area = rectangleAverage g xs ys area := by
  unfold rectangleAverage
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [eq x hx y hy]

private theorem slice_midpoint_gradient (side : Nat) (path : Int × Int → Bool) (a b : Slice) :
    ((cellSamples (heightSample side path) a.cell b.cell).slopeX (b.midpoint-b.cell),
      (cellSamples (heightSample side path) a.cell b.cell).slopeY (a.midpoint-a.cell)) =
      chartGradient path a.cell b.cell a.midpoint b.midpoint := by
  have shape : cellSamples (heightSample side path) a.cell b.cell =
      ((ColorTemplate.at path a.cell b.cell).heights (2+2*((a.cell : Rat)+(b.cell : Rat)))).shift
        (2*(side : Rat)-(a.cell : Rat)-(b.cell : Rat)) :=
    ColorTemplate.sampleHeights (ColorTemplate.at path a.cell b.cell) side a.cell b.cell
  rw [shape]
  apply Prod.ext <;> simp only [chartGradient,CellHeights.shift,CellHeights.slopeX,CellHeights.slopeY,blend] <;> ring

theorem smoothedGradient_eq_averageGradient (side : Nat) (path : Int × Int → Bool) (r x y : Rat)
    (positive : 0 < r) (small : 2*r ≤ 1)
    (xLo : 0 ≤ x-r) (xHi : x+r ≤ side) (yLo : 0 ≤ y-r) (yHi : y+r ≤ side) :
    smoothedGradient (staircaseSites side ×ˢ staircaseSites side) (heightSample side path) r x y =
      averageGradient path (x-r) (x+r) (y-r) (y+r) := by
  rw [smoothedGradient_eq_slice_average _ _ _ _ _ _ positive small]
  have width (t : Rat) : t+r-(t-r) = 2*r := by ring
  have grid (t : Rat) (lo : 0 ≤ t-r) (hi : t+r ≤ side) (s : Slice) (h : s ∈ slices (t-r) (t+r)) :
      0 ≤ s.cell ∧ s.cell+1 ≤ side :=
    (slices_in_interval _ _ (by linarith) (by rw [width]; exact small) s h).cell_in_grid lo hi
  have pairEq (a : Slice) (ha : a ∈ slices (x-r) (x+r)) (b : Slice) (hb : b ∈ slices (y-r) (y+r)) :=
    (sliceTensor_gradient side (heightSample side path) a b (grid x xLo xHi a ha)
      (grid y yLo yHi b hb)).trans (slice_midpoint_gradient side path a b)
  unfold averageGradient
  dsimp only
  rw [width x,width y]
  apply Prod.ext
  · exact rectangleAverage_congr (fun a ha b hb => congrArg Prod.fst (pairEq a ha b hb))
  · exact rectangleAverage_congr (fun a ha b hb => congrArg Prod.snd (pairEq a ha b hb))

theorem smoothedHeight_eq_averageHeight (side : Nat) (path : Int × Int → Bool) (r x y : Rat)
    (positive : 0 < r) (small : 2*r ≤ 1)
    (xLo : 0 ≤ x-r) (xHi : x+r ≤ side) (yLo : 0 ≤ y-r) (yHi : y+r ≤ side) :
    smoothedHeight (staircaseSites side ×ˢ staircaseSites side) (heightSample side path) r x y =
      rectangleAverage (fun (a b : Slice) => staircaseHeight side path a.midpoint b.midpoint)
        (slices (x-r) (x+r)) (slices (y-r) (y+r)) (2*r*(2*r)) := by
  rw [smoothedHeight_eq_slice_average _ _ _ _ _ _ positive small]
  apply rectangleAverage_congr
  intro a ha b hb
  have box (t : Rat) (s : Slice) (h : s ∈ slices (t-r) (t+r)) :=
    slices_in_interval _ _ (by linarith only [positive]) (by linarith only [small]) s h
  have xBox := box x a ha
  have yBox := box y b hb
  rw [sliceTensor_height side (heightSample side path) a b (xBox.cell_in_grid xLo xHi) (yBox.cell_in_grid yLo yHi)]
  have xMid := xBox.midpoint_in_cell
  have yMid := yBox.midpoint_in_cell
  have eq := cartesianGrid_on (fun i j => heightSample side path (i,j)) a.cell b.cell
    (a.midpoint-a.cell) (b.midpoint-b.cell) (sub_nonneg.mpr xMid.1) (by linarith only [xMid.2])
    (sub_nonneg.mpr yMid.1) (by linarith only [yMid.2])
  rw [show (a.cell : Rat)+(a.midpoint-a.cell) = a.midpoint by ring,
    show (b.cell : Rat)+(b.midpoint-b.cell) = b.midpoint by ring] at eq
  exact eq.symm

end TFNP.QuadraticKKT.StaircaseSmoothing
