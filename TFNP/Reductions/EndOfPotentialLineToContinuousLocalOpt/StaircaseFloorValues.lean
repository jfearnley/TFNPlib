import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseFloor
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseUpperBoundary

/-! # Values of the staircase field near the bottom edge -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine

private theorem blend_mono {a b c d t : ℚ} (left : a ≤ c) (right : b ≤ d) (lo : 0 ≤ t) (hi : t ≤ 1) :
    blend a b t ≤ blend c d t :=
  add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi)) (mul_le_mul_of_nonneg_left right lo)

theorem staircaseHeight_ge_background (side : Nat) (path : ℤ × ℤ → Bool) (px py : ℚ)
    (px0 : 0 ≤ px) (py0 : 0 ≤ py) :
    2*(side : ℚ)-px-py ≤ staircaseHeight side path px py := by
  let i := ⌊px⌋
  let j := ⌊py⌋
  let a := px-(i : ℚ)
  let b := py-(j : ℚ)
  have i0 : 0 ≤ i := Int.le_floor.mpr px0
  have j0 : 0 ≤ j := Int.le_floor.mpr py0
  have a0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le px)
  have b0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le py)
  have a1 : a ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [a,i]; linarith
  have b1 : b ≤ 1 := by have h := Int.lt_floor_add_one py; dsimp only [b,j]; linarith
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  have yEq : (j : ℚ)+b = py := by dsimp only [b]; ring
  let background := fun (u v : ℤ) => 2*(side : ℚ)-(u : ℚ)-(v : ℚ)
  have below (u v : ℤ) (east : i ≤ u) (north : j ≤ v) :
      background u v ≤ (staircaseColor path (u,v)).height side (u,v) := by
    have hu : 0 ≤ (u : ℚ) := by exact_mod_cast (i0.trans east)
    have hv : 0 ≤ (v : ℚ) := by exact_mod_cast (j0.trans north)
    cases staircaseColor path (u,v) <;> dsimp only [background,StaircaseColor.height] <;> linarith
  unfold staircaseHeight
  rw [← xEq,← yEq,cartesianGrid_on _ i j a b a0 a1 b0 b1]
  have eq : 2*(side : ℚ)-((i : ℚ)+a)-((j : ℚ)+b) =
      blend (blend (background i j) (background i (j+1)) b)
        (blend (background (i+1) j) (background (i+1) (j+1)) b) a := by
    unfold background blend
    push_cast
    ring
  rw [eq]
  exact blend_mono
    (blend_mono (below i j le_rfl le_rfl) (below i (j+1) le_rfl (by omega)) b0 b1)
    (blend_mono (below (i+1) j (by omega) le_rfl) (below (i+1) (j+1) (by omega) (by omega)) b0 b1)
    a0 a1

private theorem ideal_turn (a b : ℤ) :
    idealTrack 3 (a,b) = true ↔ (a ≤ 0 ∧ b = 0) ∨ (a = 0 ∧ 0 ≤ b) := by
  exact decide_eq_true_iff

private theorem ideal_color_after (i j : ℤ) (past : 1 ≤ i) (lo : 0 ≤ j) (hi : j ≤ 1) :
    staircaseColor (idealTrack 3) (i,j) = if i = 1 then .west else .southwest := by
  by_cases atWest : i = 1
  · subst i
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide +kernel
  · have notOn (a b : ℤ) (positive : 0 < a) : idealTrack 3 (a,b) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have arms := (ideal_turn a b).mp hit
      omega
    simp (disch := omega) only [staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn,notOn,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,Bool.false_or,ite_eq_right atWest]

private theorem ideal_color_floor_before (i : ℤ) (before : i ≤ 1) :
    0 ≤ (staircaseColor (idealTrack 3) (i,0)).displacement.2 := by
  by_cases regular : i ≤ -1
  · have top : touchesTop (idealTrack 3) (i,0) = true := by
      rw [touchesTop,ideal_turn]
      omega
    simp [staircaseColor,top,StaircaseColor.displacement]
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

private theorem floor_color (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (i j : ℤ) (low : j ≤ 1) :
    staircaseColor (staircasePicture x) (i,j) =
      staircaseColor (idealTrack 3) (i-32*(wireAddress x head : ℤ),j) := by
  simp (disch := omega) only [staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn,
    staircasePicture_floor x valid head start]
  congr 1 <;> ring_nf

theorem staircaseFloor_after_values (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (px py : ℚ) (past : 32*(wireAddress x head : ℚ)+1 ≤ px) (py0 : 0 ≤ py) (py1 : py ≤ 1) :
    (staircaseVelocity (staircasePicture x) px py).1 = -1 ∧
      staircaseHeight (staircaseSide x) (staircasePicture x) px py = 2*(staircaseSide x : ℚ)-px-py := by
  let i := ⌊px⌋
  let a := px-(i : ℚ)
  have a0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le px)
  have a1 : a ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [a,i]; linarith
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  have column : 32*(wireAddress x head : ℤ)+1 ≤ i := Int.le_floor.mpr (by push_cast; exact past)
  have kind (u v : ℤ) (east : i ≤ u) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
      staircaseColor (staircasePicture x) (u,v) =
        (if u-32*(wireAddress x head : ℤ) = 1 then .west else .southwest) := by
    rw [floor_color x valid head start u v v1,ideal_color_after _ _ (by omega) v0 v1]
  rw [← xEq,← zero_add py]
  constructor
  · change cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).displacement.1)
      ((i : ℚ)+a) ((0 : ℤ)+py) = -1
    rw [cartesianGrid_on _ i 0 a py a0 a1 py0 py1]
    simp (disch := omega) only [kind]
    split <;> split <;> simp [StaircaseColor.displacement,blend] <;> ring
  · change cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).height
        (staircaseSide x) (u,v)) ((i : ℚ)+a) ((0 : ℤ)+py) = _
    rw [cartesianGrid_on _ i 0 a py a0 a1 py0 py1]
    simp (disch := omega) only [kind]
    split <;> split <;> simp [StaircaseColor.height,blend] <;> ring

theorem staircaseFloor_before_vertical (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (px : ℚ) (before : px ≤ 32*(wireAddress x head : ℚ)+1) :
    0 ≤ (staircaseVelocity (staircasePicture x) px 0).2 := by
  let bend : ℤ := 32*(wireAddress x head : ℤ)
  let i := min ⌊px⌋ bend
  have a : (i : ℚ) ≤ px := by
    have lo : (i : ℚ) ≤ (⌊px⌋ : ℚ) := by exact_mod_cast (min_le_left ⌊px⌋ bend)
    exact lo.trans (Int.floor_le px)
  have b : px ≤ (i : ℚ)+1 := by
    have bendBound : px ≤ (bend : ℚ)+1 := by dsimp only [bend]; push_cast; exact before
    unfold i
    by_cases order : ⌊px⌋ ≤ bend
    · rw [min_eq_left order]
      exact (Int.lt_floor_add_one px).le
    · rw [min_eq_right (le_of_not_ge order)]
      exact bendBound
  have endColor (j : ℤ) (bound : j ≤ bend+1) :
      0 ≤ (staircaseColor (staircasePicture x) (j,0)).displacement.2 := by
    rw [floor_color x valid head start j 0 (by omega)]
    exact ideal_color_floor_before _ (by omega)
  have left := endColor i (by dsimp only [i]; omega)
  have right := endColor (i+1) (by dsimp only [i]; omega)
  have xEq : (i : ℚ)+(px-i) = px := by ring
  have zero : ((0 : ℤ) : ℚ)+0 = 0 := by norm_num
  change 0 ≤ cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).displacement.2) px 0
  conv_rhs => rw [← xEq,← zero]
  rw [cartesianGrid_on _ i 0 _ _ (by linarith) (by linarith) (by norm_num) (by norm_num)]
  simp only [blend,Int.zero_add,sub_zero,one_mul,zero_mul,add_zero]
  exact add_nonneg (mul_nonneg (by linarith) left) (mul_nonneg (by linarith) right)

theorem staircaseBottom_clipped_gain (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (px py : ℚ)
    (inside : 0 ≤ px ∧ px ≤ staircaseSide x ∧ 0 ≤ py ∧ py ≤ staircaseSide x)
    (clips : py+staircaseStepSize (staircaseSide x)*(staircaseVelocity (staircasePicture x) px py).2 < 0) :
    let side := staircaseSide x
    let path := staircasePicture x
    let dest := staircaseAdvance side path px py
    staircaseStepSize side ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py := by
  let side := staircaseSide x
  let δ := staircaseStepSize side
  let path := staircasePicture x
  let d := staircaseVelocity path px py
  have δ0 := (staircaseStepSize_pos side).le
  have δHalf := staircaseStepSize_le_half side
  have δOne := staircaseStepSize_le_one side
  have minSpeed : -1 ≤ d.2 := (abs_le.mp (staircaseVelocity_bound path px py).2).1
  have small : py ≤ 1 := by
    have moved := mul_le_mul_of_nonneg_left minSpeed δ0
    linarith only [clips,moved,δOne]
  obtain ⟨head,edge⟩ := staircase_first_vertex x valid ready
  let bend : ℚ := 32*(wireAddress x head : ℚ)
  have past : bend+1 < px := by
    by_contra! before
    have atFloor := staircaseFloor_before_vertical x valid head edge px before
    have changeBound := (staircaseVelocity_lipschitz path px 0 px py).2
    rw [sub_self,abs_zero,sub_zero,abs_of_nonneg inside.2.2.1,zero_add] at changeBound
    have vNonneg : -(2*py) ≤ d.2 := by linarith only [(abs_le.mp changeBound).1,atFloor]
    have lower := mul_le_mul_of_nonneg_left vNonneg δ0
    have stays := mul_nonneg (show 0 ≤ 1-2*δ by linarith) inside.2.2.1
    nlinarith only [lower,stays,clips]
  obtain ⟨eastward,start⟩ := staircaseFloor_after_values x valid head edge px py past.le inside.2.2.1 small
  have shiftedNonneg : 0 ≤ px-δ := by
    have bendNonneg : 0 ≤ bend := by positivity
    linarith
  have shiftedSide : px-δ ≤ side := (sub_le_self _ δ0).trans inside.2.1
  have clippedY : staircaseClip side (py+δ*d.2) = 0 := by
    unfold staircaseClip
    exact max_eq_left ((min_le_right ..).trans clips.le)
  have clippedX : staircaseClip side (px+δ*d.1) = px-δ := by
    change d.1 = -1 at eastward
    rw [eastward,show px+δ*(-1) = px-δ by ring]
    simp only [staircaseClip,min_eq_right shiftedSide,max_eq_right shiftedNonneg]
  change δ ≤ staircaseHeight side path (staircaseAdvance side path px py).1
    (staircaseAdvance side path px py).2-staircaseHeight side path px py
  unfold staircaseAdvance
  dsimp only
  rw [clippedX,clippedY,start]
  have endValue := staircaseHeight_ge_background side path (px-δ) 0 shiftedNonneg le_rfl
  linarith only [endValue,inside.2.2.1]

end TFNP.MeteredSubdivision
