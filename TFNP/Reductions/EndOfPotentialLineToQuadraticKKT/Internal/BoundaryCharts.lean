import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.StaircaseSamples
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseLeftBoundary

/-!
# Staircase chart derivatives at the boundary

At the upper and right edges the height is the background affine
function. The left edge sees the initial horizontal track, and
the bottom edge after the first turn also sees the background.
These derivatives give feasible ascent directions on the inset box.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

private theorem chartGradient_eq_slopes (side : Nat) (path : Int × Int → Bool)
    (i j : Int) (x y : Rat) :
    chartGradient path i j x y =
      ((cellSamples (heightSample side path) i j).slopeX (y-j),
       (cellSamples (heightSample side path) i j).slopeY (x-i)) := by
  have shape : cellSamples (heightSample side path) i j =
      ((ColorTemplate.at path i j).heights (2+2*((i : Rat)+(j : Rat)))).shift
        (2*(side : Rat)-(i : Rat)-(j : Rat)) :=
    ColorTemplate.sampleHeights (ColorTemplate.at path i j) side i j
  rw [shape]
  apply Prod.ext <;> simp only [chartGradient,CellHeights.shift,CellHeights.slopeX,CellHeights.slopeY,blend] <;> ring

private theorem heightSample_eq_height (side : Nat) (path : Int × Int → Bool) (i j : Int) :
    heightSample side path (i,j) = staircaseHeight side path (i : Rat) (j : Rat) := by
  unfold staircaseHeight
  have atCorner := cartesianGrid_on (fun a b => heightSample side path (a,b)) i j 0 0
    le_rfl zero_le_one le_rfl zero_le_one
  simp only [add_zero,blend,sub_zero,one_mul,zero_mul] at atCorner
  exact atCorner.symm

private theorem chartGradient_background (source : EndOfPotentialLine.Instance)
    (i j : Int) (x y : Rat)
    (corners : ∀ dx dy : Int, 0 ≤ dx → dx ≤ 1 → 0 ≤ dy → dy ≤ 1 →
      heightSample (staircaseSide source) (staircasePicture source) (i+dx,j+dy) =
        2*(staircaseSide source : Rat)-((i+dx : Int) : Rat)-((j+dy : Int) : Rat)) :
    chartGradient (staircasePicture source) i j x y = (-1,-1) := by
  rw [chartGradient_eq_slopes (staircaseSide source)]
  have h (dx dy : Int) (hx : dx = 0 ∨ dx = 1) (hy : dy = 0 ∨ dy = 1) :=
    corners dx dy (by omega) (by omega) (by omega) (by omega)
  have bl := h 0 0 (Or.inl rfl) (Or.inl rfl)
  have tl := h 0 1 (Or.inl rfl) (Or.inr rfl)
  have br := h 1 0 (Or.inr rfl) (Or.inl rfl)
  have tr := h 1 1 (Or.inr rfl) (Or.inr rfl)
  simp only [add_zero] at bl br tl
  apply Prod.ext <;> simp only [cellSamples,CellHeights.slopeX,CellHeights.slopeY,blend,bl,br,tl,tr,
    Int.cast_add,Int.cast_one] <;> ring

theorem chartGradient_upper (source : EndOfPotentialLine.Instance) (valid : source.valid = true)
    (i j : Int) (x y : Rat)
    (near : (staircaseSide source : Int)-2 ≤ i ∨ (staircaseSide source : Int)-2 ≤ j) :
    chartGradient (staircasePicture source) i j x y = (-1,-1) := by
  apply chartGradient_background
  intro dx dy hx _ hy _
  rw [heightSample_eq_height]
  apply (staircaseOutside_values source valid _ _ ?_).2
  have near' : (staircaseSide source : Int)-2 ≤ i+dx ∨ (staircaseSide source : Int)-2 ≤ j+dy := by omega
  rcases near' with xNear | yNear
  · exact Or.inl (by exact_mod_cast xNear)
  · exact Or.inr (by exact_mod_cast yNear)

theorem chartGradient_bottom_after (source : EndOfPotentialLine.Instance) (valid : source.valid = true)
    (head : MeteredVertex source) (start : (meteredWireGraph source valid).next (wireGraphStart source) = some head)
    (i : Int) (x y : Rat) (past : 32*(wireAddress source head : Int)+1 ≤ i) :
    chartGradient (staircasePicture source) i 0 x y = (-1,-1) := by
  apply chartGradient_background
  intro dx dy hx _ hy0 hy1
  rw [heightSample_eq_height]
  apply (staircaseFloor_after_values source valid head start _ _ ?_ ?_ ?_).2
  · exact_mod_cast (show 32*(wireAddress source head : Int)+1 ≤ i+dx by omega)
  · exact_mod_cast (show 0 ≤ (0 : Int)+dy by omega)
  · exact_mod_cast (show (0 : Int)+dy ≤ 1 by omega)

private theorem left_sample (source : EndOfPotentialLine.Instance) (valid : source.valid = true)
    (head : MeteredVertex source) (start : (meteredWireGraph source valid).next (wireGraphStart source) = some head)
    (i j : Int) (left : i ≤ 1) (y0 : 0 ≤ j) :
    heightSample (staircaseSide source) (staircasePicture source) (i,j) =
      if j = 0 then 2*(staircaseSide source : Rat)+2+i else 2*(staircaseSide source : Rat)-i-j := by
  have color : staircaseColor (staircasePicture source) (i,j) = staircaseColor (fun p => p.2 == 0) (i,j) := by
    simp (disch := omega) only [staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn,
      staircasePicture_left source valid head start]
    rfl
  unfold heightSample
  rw [color,staircaseColor_horizontal 0]
  by_cases jZero : j = 0
  · subst j
    have oneNe : (1 : Int) ≠ 0 := by decide
    simp [StaircaseColor.height]
  · have north : j+1 ≠ 0 := by omega
    have west : j+2 ≠ 0 := by omega
    simp only [jZero,north,west,↓reduceIte]
    split <;> rfl

theorem chartGradient_left (source : EndOfPotentialLine.Instance) (valid : source.valid = true)
    (head : MeteredVertex source) (start : (meteredWireGraph source valid).next (wireGraphStart source) = some head)
    (j : Int) (x y : Rat) (j0 : 0 ≤ j) :
    chartGradient (staircasePicture source) 0 j x y =
      if j = 0 then (1-2*y,-3-2*x) else (-1,-1) := by
  rw [chartGradient_eq_slopes (staircaseSide source)]
  simp only [cellSamples,Int.zero_add]
  have h := left_sample source valid head start
  rw [h 0 j (by decide) j0,h 1 j (by decide) j0,
    h 0 (j+1) (by decide) (by omega),h 1 (j+1) (by decide) (by omega)]
  have nonzero : j+1 ≠ 0 := by omega
  by_cases zero : j = 0
  · subst j
    have oneNe : (1 : Int) ≠ 0 := by decide
    simp only [Int.zero_add,ite_eq_right oneNe,↓reduceIte,Int.cast_zero,Int.cast_one,sub_zero,CellHeights.slopeX,CellHeights.slopeY,blend]
    apply Prod.ext <;> simp only <;> ring_nf
  · simp only [ite_eq_right zero,ite_eq_right nonzero,Int.cast_zero,Int.cast_one,Int.cast_add,sub_zero,
      CellHeights.slopeX,CellHeights.slopeY,blend]
    apply Prod.ext <;> simp only <;> ring_nf

end TFNP.QuadraticKKT.StaircaseSmoothing
