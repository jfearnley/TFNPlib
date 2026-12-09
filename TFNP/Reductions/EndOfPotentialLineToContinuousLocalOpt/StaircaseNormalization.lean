import TFNP.Problems.ContinuousLocalOpt.Grid
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseRecovery

/-! # Normalize the staircase potential and update to the unit cube -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine ContinuousLocalOpt

def staircaseHeightLimit (side : Nat) : ℚ := 4*(side : ℚ)+2

theorem staircaseHeightLimit_pos (side : Nat) : 0 < staircaseHeightLimit side := by
  unfold staircaseHeightLimit
  positivity

def boundedHeightSample (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ) : ℚ :=
  max 0 (min (staircaseHeightLimit side) ((staircaseColor path (i,j)).height side (i,j)))

theorem boundedHeightSample_bound (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ) :
    |boundedHeightSample side path i j| ≤ staircaseHeightLimit side := by
  unfold boundedHeightSample
  rw [abs_of_nonneg (le_max_left ..)]
  exact max_le (staircaseHeightLimit_pos side).le (min_le_left ..)

theorem boundedHeightSample_on (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ)
    (inside : 0 ≤ i ∧ i ≤ side ∧ 0 ≤ j ∧ j ≤ side) :
    boundedHeightSample side path i j = (staircaseColor path (i,j)).height side (i,j) := by
  have limits := StaircaseColor.height_bound side (i,j) (staircaseColor path (i,j))
    ⟨inside.1,inside.2.1⟩ ⟨inside.2.2.1,inside.2.2.2⟩
  simp only [boundedHeightSample,staircaseHeightLimit,min_eq_right limits.2,max_eq_right limits.1]

theorem boundedHeight_on (side : Nat) (path : ℤ × ℤ → Bool) (px py : ℚ) (sidePos : 0 < side)
    (inside : 0 ≤ px ∧ px ≤ side ∧ 0 ≤ py ∧ py ≤ side) :
    cartesianGrid (boundedHeightSample side path) px py = staircaseHeight side path px py := by
  let i := boxCell side ⌊px⌋
  let j := boxCell side ⌊py⌋
  let a := px-(i : ℚ)
  let b := py-(j : ℚ)
  have iBox := boxCell_bounds side sidePos ⌊px⌋
  have jBox := boxCell_bounds side sidePos ⌊py⌋
  have iCell : InUnitCell i px :=
    InUnitCell.in_boxCell side sidePos ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩ inside.1 inside.2.1
  have jCell : InUnitCell j py :=
    InUnitCell.in_boxCell side sidePos ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩ inside.2.2.1 inside.2.2.2
  have a0 : 0 ≤ a := sub_nonneg.mpr iCell.1
  have b0 : 0 ≤ b := sub_nonneg.mpr jCell.1
  have a1 : a ≤ 1 := by dsimp only [a]; linarith only [iCell.2]
  have b1 : b ≤ 1 := by dsimp only [b]; linarith only [jCell.2]
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  have yEq : (j : ℚ)+b = py := by dsimp only [b]; ring
  have bounded (u v : ℤ) (us : u = i ∨ u = i+1) (vs : v = j ∨ v = j+1) :
      boundedHeightSample side path u v = (staircaseColor path (u,v)).height side (u,v) :=
    boundedHeightSample_on side path u v ⟨by omega,by omega,by omega,by omega⟩
  unfold staircaseHeight
  rw [← xEq,← yEq,cartesianGrid_on _ i j a b a0 a1 b0 b1,cartesianGrid_on _ i j a b a0 a1 b0 b1,
    bounded i j (.inl rfl) (.inl rfl),bounded i (j+1) (.inl rfl) (.inr rfl),
    bounded (i+1) j (.inr rfl) (.inl rfl),bounded (i+1) (j+1) (.inr rfl) (.inr rfl)]

def normalizedStaircasePotential (x : EndOfPotentialLine.Instance) (p : Point) : ℚ :=
  let side := staircaseSide x
  1-staircaseHeight side (staircasePicture x) (side*p 0) (side*p 1)/staircaseHeightLimit side

def normalizedStaircaseUpdate (x : EndOfPotentialLine.Instance) (p : Point) : Point :=
  let side := staircaseSide x
  let dest := staircaseAdvance side (staircasePicture x) (side*p 0) (side*p 1)
  fun i => if i.val = 0 then dest.1/side else if i.val = 1 then dest.2/side else p i

def staircaseTolerance (side : Nat) : ℚ := staircaseStepSize side/(4*staircaseHeightLimit side)

theorem staircaseTolerance_pos (side : Nat) : 0 < staircaseTolerance side :=
  div_pos (staircaseStepSize_pos side) (mul_pos (by norm_num) (staircaseHeightLimit_pos side))

theorem scaledPoint_in_box (side : Nat) (p : Point) (inside : InCube p) :
    0 ≤ (side : ℚ)*p 0 ∧ (side : ℚ)*p 0 ≤ side ∧ 0 ≤ (side : ℚ)*p 1 ∧ (side : ℚ)*p 1 ≤ side := by
  have coord (i : Fin 3) : 0 ≤ (side : ℚ)*p i ∧ (side : ℚ)*p i ≤ side := by
    have nonneg : (0 : ℚ) ≤ side := Nat.cast_nonneg _
    exact ⟨mul_nonneg nonneg (inside i).1,
      (mul_le_mul_of_nonneg_left (inside i).2 nonneg).trans_eq (mul_one _)⟩
  exact ⟨(coord 0).1,(coord 0).2,(coord 1).1,(coord 1).2⟩

theorem normalizedStaircasePotential_unit (x : EndOfPotentialLine.Instance) (p : Point) (inside : InCube p) :
    0 ≤ normalizedStaircasePotential x p ∧ normalizedStaircasePotential x p ≤ 1 := by
  let side := staircaseSide x
  let path := staircasePicture x
  let px := (side : ℚ)*p 0
  let py := (side : ℚ)*p 1
  obtain ⟨px0,pxSide,py0,pySide⟩ := scaledPoint_in_box side p inside
  have high : staircaseHeight side path px py ≤ staircaseHeightLimit side := by
    rw [← boundedHeight_on side path px py (staircaseSide_pos x) ⟨px0,pxSide,py0,pySide⟩]
    exact (le_abs_self _).trans (cartesianGrid_bounded _ _ (boundedHeightSample_bound side path) px py)
  have low : 0 ≤ staircaseHeight side path px py := by
    have bg := staircaseHeight_ge_background side path px py px0 py0
    linarith only [bg,pxSide,pySide]
  change 0 ≤ 1-staircaseHeight side path px py/staircaseHeightLimit side ∧
    1-staircaseHeight side path px py/staircaseHeightLimit side ≤ 1
  have pos := staircaseHeightLimit_pos side
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using high)),sub_le_self _ (div_nonneg low pos.le)⟩

theorem normalizedStaircaseUpdate_inCube (x : EndOfPotentialLine.Instance) (p : Point) (inside : InCube p) :
    InCube (normalizedStaircaseUpdate x p) := by
  have sidePos : (0 : ℚ) < staircaseSide x := by exact_mod_cast staircaseSide_pos x
  have dest := staircaseAdvance_in_box (staircaseSide x) (staircasePicture x)
    (staircaseSide x*p 0) (staircaseSide x*p 1)
  have unit (r : ℚ) (low : 0 ≤ r) (high : r ≤ staircaseSide x) :
      0 ≤ r/(staircaseSide x : ℚ) ∧ r/(staircaseSide x : ℚ) ≤ 1 :=
    ⟨div_nonneg low sidePos.le,(div_le_iff₀ sidePos).mpr (by simpa using high)⟩
  intro i
  unfold normalizedStaircaseUpdate
  split
  · exact unit _ dest.1 dest.2.1
  · split
    · exact unit _ dest.2.2.1 dest.2.2.2
    · exact inside i

theorem normalizedStaircase_recovers (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (p : Point) (inside : InCube p)
    (stationary : normalizedStaircasePotential x p-staircaseTolerance (staircaseSide x) ≤
      normalizedStaircasePotential x (normalizedStaircaseUpdate x p)) :
    ∃ answer, decodeStaircaseEndpoint x ((staircaseSide x : ℚ)*p 0) = some answer ∧
      EndOfPotentialLine.IsSolution x answer := by
  let side := staircaseSide x
  let path := staircasePicture x
  let px := (side : ℚ)*p 0
  let py := (side : ℚ)*p 1
  let limits := staircaseHeightLimit side
  let dest := staircaseAdvance side path px py
  let δ := staircaseStepSize side
  have sidePos : (0 : ℚ) < side := by exact_mod_cast staircaseSide_pos x
  have pos := staircaseHeightLimit_pos side
  obtain improves | found := staircaseAdvance_gain_or_endpoint x valid ready px py (scaledPoint_in_box side p inside)
  · have first : (side : ℚ)*normalizedStaircaseUpdate x p 0 = dest.1 := by
      change (side : ℚ)*(dest.1/side) = _
      rw [← mul_div_assoc,mul_comm (side : ℚ),mul_div_cancel_right₀ _ sidePos.ne']
    have second : (side : ℚ)*normalizedStaircaseUpdate x p 1 = dest.2 := by
      change (side : ℚ)*(dest.2/side) = _
      rw [← mul_div_assoc,mul_comm (side : ℚ),mul_div_cancel_right₀ _ sidePos.ne']
    change 1-staircaseHeight side path px py/limits-δ/(4*limits) ≤
      1-staircaseHeight side path ((side : ℚ)*normalizedStaircaseUpdate x p 0)
        ((side : ℚ)*normalizedStaircaseUpdate x p 1)/limits at stationary
    rw [first,second] at stationary
    have gap : (staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py)/limits ≤ δ/(4*limits) := by
      change 1-staircaseHeight side path px py/limits-δ/(4*limits) ≤
        1-staircaseHeight side path dest.1 dest.2/limits at stationary
      rw [sub_div]
      linarith
    have scaled := (div_le_iff₀ pos).mp gap
    have cancel : δ/(4*limits)*limits = δ/4 := by
      have limitsNonzero : limits ≠ 0 := pos.ne'
      field_simp [limitsNonzero]
    rw [cancel] at scaled
    have δpos := staircaseStepSize_pos side
    change δ/2 ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py at improves
    have : False := by linarith only [improves,scaled,δpos]
    exact this.elim
  · exact found

end TFNP.MeteredSubdivision
