module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridStep

/-! # Split a short straight segment at the grid seams -/

namespace TFNP.MeteredSubdivision

public section

@[expose] def InUnitCell (cell : ℤ) (p : ℚ) : Prop :=
  (cell : ℚ) ≤ p ∧ p ≤ (cell : ℚ)+1

@[expose] def boxCell (side : Nat) (i : ℤ) : ℤ :=
  min ((side : ℤ)-1) (max 0 i)

theorem boxCell_bounds (side : Nat) (sidePos : 0 < side) (i : ℤ) :
    0 ≤ boxCell side i ∧ boxCell side i+1 ≤ side := by
  unfold boxCell
  omega

theorem InUnitCell.in_boxCell (side : Nat) (sidePos : 0 < side) {p : ℚ} {i : ℤ}
    (inside : InUnitCell i p) (p0 : 0 ≤ p) (pSide : p ≤ side) : InUnitCell (boxCell side i) p := by
  have sideOne : (1 : ℚ) ≤ side := by exact_mod_cast sidePos
  rcases inside with ⟨low,high⟩
  unfold boxCell
  by_cases i0 : 0 ≤ i
  · rw [max_eq_right i0]
    by_cases within : i ≤ (side : ℤ)-1
    · rw [min_eq_right within]
      exact ⟨low,high⟩
    · rw [min_eq_left (by omega : (side : ℤ)-1 ≤ i)]
      have beyond : (side : ℤ) ≤ i := by omega
      have ratBeyond : (side : ℚ) ≤ (i : ℚ) := by exact_mod_cast beyond
      unfold InUnitCell
      push_cast
      exact ⟨by linarith only [ratBeyond,low],by linarith only [pSide]⟩
  · rw [max_eq_left (le_of_not_ge i0),min_eq_right (by omega : 0 ≤ (side : ℤ)-1)]
    have negative : i ≤ -1 := by omega
    have ratNegative : (i : ℚ) ≤ -1 := by exact_mod_cast negative
    unfold InUnitCell
    push_cast
    exact ⟨p0,by linarith only [ratNegative,high]⟩

/-- Along an axis, a segment of length at most one needs at most two
closed unit cells. The seam time may equal the end of the segment. -/
structure AxisTrace (start speed duration : ℚ) where
  first : ℤ
  second : ℤ
  seam : ℚ
  seam_nonneg : 0 ≤ seam
  seam_le_duration : seam ≤ duration
  before : ∀ t, 0 ≤ t → t ≤ seam → InUnitCell first (start+t*speed)
  after : ∀ t, seam ≤ t → t ≤ duration → InUnitCell second (start+t*speed)

private def forwardAxisTrace (start speed duration : ℚ) (speedNonneg : 0 ≤ speed)
    (durationNonneg : 0 ≤ duration) (displacement : duration*speed ≤ 1) : AxisTrace start speed duration := by
  let cell := ⌊start⌋
  have floorLo : (cell : ℚ) ≤ start := Int.floor_le _
  have floorHi : start < (cell : ℚ)+1 := Int.lt_floor_add_one _
  by_cases inside : start+duration*speed ≤ (cell : ℚ)+1
  · refine ⟨cell,cell,duration,durationNonneg,le_rfl,?_,?_⟩
    · intro t nonneg before
      exact ⟨by linarith [mul_nonneg nonneg speedNonneg],
        (add_le_add (le_refl start) (mul_le_mul_of_nonneg_right before speedNonneg)).trans inside⟩
    · intro t after limit
      rw [le_antisymm limit after]
      exact ⟨by linarith [mul_nonneg durationNonneg speedNonneg],inside⟩
  · have speedPos : 0 < speed := by
      rcases speedNonneg.eq_or_lt with zero | pos
      · simp only [← zero,mul_zero,add_zero] at inside
        exact (inside floorHi.le).elim
      · exact pos
    let seam := ((cell : ℚ)+1-start)/speed
    have seamNonneg : 0 ≤ seam := div_nonneg (by linarith) speedNonneg
    have seamLe : seam ≤ duration := (div_le_iff₀ speedPos).mpr (by linarith)
    have atSeam : start+seam*speed = (cell : ℚ)+1 := by
      dsimp only [seam]
      rw [div_mul_cancel₀ _ speedPos.ne']
      ring
    refine ⟨cell,cell+1,seam,seamNonneg,seamLe,?_,?_⟩
    · intro t nonneg before
      refine ⟨by linarith [mul_nonneg nonneg speedNonneg], ?_⟩
      rw [← atSeam]
      exact add_le_add (le_refl start) (mul_le_mul_of_nonneg_right before speedNonneg)
    · intro t after limit
      have lower := add_le_add (le_refl start) (mul_le_mul_of_nonneg_right after speedNonneg)
      have upper := mul_le_mul_of_nonneg_right limit speedNonneg
      rw [atSeam] at lower
      unfold InUnitCell
      push_cast
      exact ⟨lower,by linarith⟩

noncomputable def axisTrace (start speed duration : ℚ) (durationNonneg : 0 ≤ duration)
    (displacement : duration*|speed| ≤ 1) : AxisTrace start speed duration := by
  by_cases speedNonneg : 0 ≤ speed
  · exact forwardAxisTrace start speed duration speedNonneg durationNonneg
      (by simpa only [abs_of_nonneg speedNonneg] using displacement)
  · have negative := le_of_not_ge speedNonneg
    let reflected := forwardAxisTrace (-start) (-speed) duration (neg_nonneg.mpr negative) durationNonneg
      (by simpa only [abs_of_nonpos negative] using displacement)
    refine ⟨-reflected.first-1,-reflected.second-1,reflected.seam,reflected.seam_nonneg,reflected.seam_le_duration,?_,?_⟩
    · intro t nonneg before
      obtain ⟨lo,hi⟩ := reflected.before t nonneg before
      unfold InUnitCell
      push_cast
      constructor <;> linarith
    · intro t after limit
      obtain ⟨lo,hi⟩ := reflected.after t after limit
      unfold InUnitCell
      push_cast
      constructor <;> linarith

private theorem axisDistance (v duration : ℚ) (step : 0 ≤ duration) (speed : |v| ≤ 1) :
    duration*|v| ≤ duration := by simpa only [mul_one] using mul_le_mul_of_nonneg_left speed step

/-- Split a straight segment into three intervals, one for each side of
the two ordered axis seams. Local improvement bounds add across them. -/
theorem shortGridSegment_gain (F : ℚ → ℚ → ℚ) (x y vx vy duration gain : ℚ)
    (step : 0 ≤ duration) (short : duration ≤ 1) (horizontal : |vx| ≤ 1) (vertical : |vy| ≤ 1)
    (localGain : ∀ (i j : ℤ) (l r : ℚ), 0 ≤ l → l ≤ r → r ≤ duration →
      InUnitCell i (x+l*vx) → InUnitCell j (y+l*vy) →
      InUnitCell i (x+r*vx) → InUnitCell j (y+r*vy) →
      (r-l)*gain ≤ F (x+r*vx) (y+r*vy)-F (x+l*vx) (y+l*vy)) :
    duration*gain ≤ F (x+duration*vx) (y+duration*vy)-F x y := by
  let h := axisTrace x vx duration step ((axisDistance vx duration step horizontal).trans short)
  let v := axisTrace y vy duration step ((axisDistance vy duration step vertical).trans short)
  let height := fun t => F (x+t*vx) (y+t*vy)
  have telescope (l r : ℚ)
      (first : (l-0)*gain ≤ height l-height 0) (middle : (r-l)*gain ≤ height r-height l)
      (last : (duration-r)*gain ≤ height duration-height r) :
      duration*gain ≤ F (x+duration*vx) (y+duration*vy)-F x y := by
    have joined := add_le_add (add_le_add first middle) last
    have zero : height 0 = F x y := by simp [height]
    rw [← zero]
    change duration*gain ≤ height duration-height 0
    linarith only [joined]
  rcases le_total h.seam v.seam with horizontalFirst | verticalFirst
  · apply telescope h.seam v.seam
    · exact localGain h.first v.first 0 h.seam le_rfl h.seam_nonneg h.seam_le_duration
        (h.before _ le_rfl h.seam_nonneg) (v.before _ le_rfl v.seam_nonneg)
        (h.before _ h.seam_nonneg le_rfl) (v.before _ h.seam_nonneg horizontalFirst)
    · exact localGain h.second v.first h.seam v.seam h.seam_nonneg horizontalFirst v.seam_le_duration
        (h.after _ le_rfl h.seam_le_duration) (v.before _ h.seam_nonneg horizontalFirst)
        (h.after _ horizontalFirst v.seam_le_duration) (v.before _ v.seam_nonneg le_rfl)
    · exact localGain h.second v.second v.seam duration v.seam_nonneg v.seam_le_duration le_rfl
        (h.after _ horizontalFirst v.seam_le_duration) (v.after _ le_rfl v.seam_le_duration)
        (h.after _ h.seam_le_duration le_rfl) (v.after _ v.seam_le_duration le_rfl)
  · apply telescope v.seam h.seam
    · exact localGain h.first v.first 0 v.seam le_rfl v.seam_nonneg v.seam_le_duration
        (h.before _ le_rfl h.seam_nonneg) (v.before _ le_rfl v.seam_nonneg)
        (h.before _ v.seam_nonneg verticalFirst) (v.before _ v.seam_nonneg le_rfl)
    · exact localGain h.first v.second v.seam h.seam v.seam_nonneg verticalFirst h.seam_le_duration
        (h.before _ v.seam_nonneg verticalFirst) (v.after _ le_rfl v.seam_le_duration)
        (h.before _ h.seam_nonneg le_rfl) (v.after _ verticalFirst h.seam_le_duration)
    · exact localGain h.second v.second h.seam duration h.seam_nonneg h.seam_le_duration le_rfl
        (h.after _ le_rfl h.seam_le_duration) (v.after _ verticalFirst h.seam_le_duration)
        (h.after _ h.seam_le_duration le_rfl) (v.after _ v.seam_le_duration le_rfl)

end

end TFNP.MeteredSubdivision
