import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.StaircaseDirection

/-!
# Splitting the averaging box at staircase cell seams

An interval shorter than one meets at most two unit cells in
positive length. The average of a bilinear chart's gradient on a
rectangle is its gradient at the midpoint of that rectangle.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open MeteredSubdivision

structure Slice where
  cell : Int
  lo : Rat
  hi : Rat

def Slice.width (s : Slice) : Rat := s.hi-s.lo

noncomputable def Slice.midpoint (s : Slice) : Rat := (s.lo+s.hi)/2

noncomputable def slices (lo hi : Rat) : List Slice :=
  let i := ⌊lo⌋
  let seam : Rat := (i : Rat)+1
  if hi ≤ seam then [⟨i,lo,hi⟩] else [⟨i,lo,seam⟩,⟨i+1,seam,hi⟩]

structure Slice.InInterval (s : Slice) (lo hi : Rat) : Prop where
  lower : lo ≤ s.lo
  upper : s.hi ≤ hi
  positive : s.lo < s.hi
  lowerCell : (s.cell : Rat) ≤ s.lo
  upperCell : s.hi ≤ (s.cell : Rat)+1

theorem slices_in_interval (lo hi : Rat) (widthPos : lo < hi) (widthSmall : hi-lo ≤ 1) :
    ∀ s ∈ slices lo hi, s.InInterval lo hi := by
  let i := ⌊lo⌋
  have low : (i : Rat) ≤ lo := Int.floor_le _
  have high : lo < (i : Rat)+1 := Int.lt_floor_add_one _
  change ∀ s : Slice, s ∈ (if hi ≤ (i : Rat)+1 then [Slice.mk i lo hi] else
    [Slice.mk i lo ((i : Rat)+1), Slice.mk (i+1) ((i : Rat)+1) hi]) → s.InInterval lo hi
  split
  · rename_i within
    intro s member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨le_rfl,le_rfl,widthPos,low,within⟩
  · rename_i outside
    intro s member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨le_rfl,le_of_not_ge outside,high,low,le_rfl⟩
    · obtain rfl := List.mem_singleton.mp tail
      refine ⟨high.le,le_rfl,lt_of_not_ge outside,?_,?_⟩
      · simp
      · simp only [Int.cast_add,Int.cast_one]
        linarith only [high,widthSmall]

theorem slices_width (lo hi : Rat) : ((slices lo hi).map Slice.width).sum = hi-lo := by
  dsimp only [slices]
  split <;> simp [Slice.width]

theorem Slice.InInterval.midpoint_in_cell {s : Slice} {lo hi : Rat} (h : s.InInterval lo hi) :
    InUnitCell s.cell s.midpoint := by
  unfold InUnitCell Slice.midpoint
  exact ⟨by linarith only [h.lowerCell,h.positive],by linarith only [h.upperCell,h.positive]⟩

theorem Slice.InInterval.midpoint_in_interval {s : Slice} {lo hi : Rat} (h : s.InInterval lo hi) :
    lo ≤ s.midpoint ∧ s.midpoint ≤ hi := by
  unfold Slice.midpoint
  exact ⟨by linarith only [h.lower,h.positive],by linarith only [h.upper,h.positive]⟩

theorem Slice.InInterval.cell_in_grid {side : Nat} {s : Slice} {lo hi : Rat}
    (h : s.InInterval lo hi) (lo0 : 0 ≤ lo) (hiSide : hi ≤ side) :
    0 ≤ s.cell ∧ s.cell+1 ≤ side := by
  constructor
  · by_contra! neg
    have low : s.cell+1 ≤ 0 := by omega
    have bound : (s.cell : Rat)+1 ≤ 0 := by exact_mod_cast low
    linarith only [h.upperCell,h.lower,h.positive,lo0,bound]
  · by_contra! large
    have hi : (side : Int) ≤ s.cell := by omega
    have bound : (side : Rat) ≤ s.cell := by exact_mod_cast hi
    linarith only [h.lowerCell,h.upper,h.positive,hiSide,bound]

def rectangleAverage (f : Slice → Slice → Rat) (xs ys : List Slice) (area : Rat) : Rat :=
  (xs.map fun x => (ys.map fun y => x.width*y.width*f x y).sum).sum / area

private theorem rectangleAverage_ge_aux (f : Slice → Slice → Rat) (xs ys : List Slice) (rate : Rat)
    (xPos : ∀ x ∈ xs, 0 ≤ x.width) (yPos : ∀ y ∈ ys, 0 ≤ y.width)
    (bounds : ∀ x ∈ xs, ∀ y ∈ ys, rate ≤ f x y) :
    (xs.map Slice.width).sum*((ys.map Slice.width).sum*rate) ≤
      (xs.map fun x => (ys.map fun y => x.width*y.width*f x y).sum).sum := by
  have row (x : Slice) (inX : x ∈ xs) :
      x.width*((ys.map Slice.width).sum*rate) ≤ (ys.map fun y => x.width*y.width*f x y).sum := by
    have x0 := xPos x inX
    have rowBounds := bounds x inX
    clear bounds
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have y0 := yPos y List.mem_cons_self
      have term := mul_le_mul_of_nonneg_left (rowBounds y List.mem_cons_self) (mul_nonneg x0 y0)
      have tail := ih (fun z hz => yPos z (List.mem_cons_of_mem _ hz))
        (fun z hz => rowBounds z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons]
      nlinarith only [term,tail]
  clear bounds xPos yPos
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have term := row x List.mem_cons_self
    have tail := ih (fun z hz => row z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons]
    nlinarith only [term,tail]

/-- Averaging over a rectangle preserves a lower bound shared by all
of its chart pieces. -/
theorem rectangleAverage_ge (f : Slice → Slice → Rat) (xLo xHi yLo yHi rate : Rat)
    (xPos : xLo < xHi) (xSmall : xHi-xLo ≤ 1) (yPos : yLo < yHi) (ySmall : yHi-yLo ≤ 1)
    (bounds : ∀ x ∈ slices xLo xHi, ∀ y ∈ slices yLo yHi, rate ≤ f x y) :
    rate ≤ rectangleAverage f (slices xLo xHi) (slices yLo yHi) ((xHi-xLo)*(yHi-yLo)) := by
  let xs := slices xLo xHi
  let ys := slices yLo yHi
  have widthsX (x : Slice) (h : x ∈ xs) : 0 ≤ x.width :=
    sub_nonneg.mpr (slices_in_interval xLo xHi xPos xSmall x h).positive.le
  have widthsY (y : Slice) (h : y ∈ ys) : 0 ≤ y.width :=
    sub_nonneg.mpr (slices_in_interval yLo yHi yPos ySmall y h).positive.le
  have ge := rectangleAverage_ge_aux f xs ys rate widthsX widthsY bounds
  rw [show (xs.map Slice.width).sum = xHi-xLo from slices_width xLo xHi,
    show (ys.map Slice.width).sum = yHi-yLo from slices_width yLo yHi] at ge
  unfold rectangleAverage
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr xPos) (sub_pos.mpr yPos))).mpr
  convert ge using 1
  ring

end TFNP.QuadraticKKT.StaircaseSmoothing
