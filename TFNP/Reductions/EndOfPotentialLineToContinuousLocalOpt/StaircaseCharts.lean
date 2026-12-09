import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProgram

/-! # Local charts for the dilated staircase -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

private theorem near_multiple (fine coarse : Nat)
    (lo : 32*coarse ≤ fine+15) (hi : fine ≤ 32*coarse+15) :
    (fine%32 = 0 ↔ fine = 32*coarse) ∧
      (32*coarse ≤ fine → fine/32 = coarse) ∧
      (fine < 32*coarse → 0 < coarse ∧ fine/32 = coarse-1) := by
  omega

def staircaseWest (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  0 < p.x && staircaseEast x ⟨p.x-1,p.y⟩

def staircaseSouth (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  0 < p.y && staircaseNorth x ⟨p.x,p.y-1⟩

theorem staircaseWest_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseWest x p = true ↔ westArm (meteredWireGraph x valid) (wireAddress x) p := by
  unfold staircaseWest
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,staircaseEast_correct x valid]
  constructor
  · rintro ⟨pos,a,b,edge,row,lo,hi⟩
    exact ⟨a,b,edge,row,by dsimp at lo; omega,by dsimp at hi; omega⟩
  · rintro ⟨a,b,edge,row,lo,hi⟩
    exact ⟨by omega,a,b,edge,row,by dsimp; omega,by dsimp; omega⟩

theorem staircaseSouth_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseSouth x p = true ↔ southArm (meteredWireGraph x valid) (wireAddress x) p := by
  unfold staircaseSouth
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,staircaseNorth_correct x valid]
  constructor
  · rintro ⟨pos,a,b,edge,column,lo,hi⟩
    exact ⟨a,b,edge,column,by dsimp at lo; omega,by dsimp at hi; omega⟩
  · rintro ⟨a,b,edge,column,lo,hi⟩
    exact ⟨by omega,a,b,edge,column,by dsimp; omega,by dsimp; omega⟩

/-- A track in a chart centered on a coarse vertex can only use one of the
four axes through the center. The inequalities include each arm's endpoint. -/
theorem widenedTrack_chart (x : EndOfPotentialLine.Instance) (a b s t : Nat)
    (sxlo : 32*a ≤ s+15) (sxhi : s ≤ 32*a+15)
    (tylo : 32*b ≤ t+15) (tyhi : t ≤ 32*b+15) :
    widenedTrack x ⟨s,t⟩ = true ↔
      (t = 32*b ∧ 32*a ≤ s ∧ staircaseEast x ⟨a,b⟩ = true) ∨
      (t = 32*b ∧ s ≤ 32*a ∧ staircaseWest x ⟨a,b⟩ = true) ∨
      (s = 32*a ∧ 32*b ≤ t ∧ staircaseNorth x ⟨a,b⟩ = true) ∨
      (s = 32*a ∧ t ≤ 32*b ∧ staircaseSouth x ⟨a,b⟩ = true) := by
  obtain ⟨sx,sa,sb⟩ := near_multiple s a sxlo sxhi
  obtain ⟨ty,ta,tb⟩ := near_multiple t b tylo tyhi
  change ((t%32 == 0 && (staircaseEast x ⟨s/32,t/32⟩ ||
      (s%32 == 0 && 0 < s/32 && staircaseEast x ⟨s/32-1,t/32⟩))) ||
    (s%32 == 0 && (staircaseNorth x ⟨s/32,t/32⟩ ||
      (t%32 == 0 && 0 < t/32 && staircaseNorth x ⟨s/32,t/32-1⟩)))) = true ↔ _
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,sx,ty,staircaseWest,
    staircaseSouth]
  have horizontal : (t = 32*b ∧ (staircaseEast x ⟨s/32,t/32⟩ = true ∨
      (s = 32*a ∧ 0 < s/32) ∧ staircaseEast x ⟨s/32-1,t/32⟩ = true)) ↔
      (t = 32*b ∧ 32*a ≤ s ∧ staircaseEast x ⟨a,b⟩ = true) ∨
      (t = 32*b ∧ s ≤ 32*a ∧ 0 < a ∧ staircaseEast x ⟨a-1,b⟩ = true) := by
    by_cases row : t = 32*b
    · have div := ta (by omega)
      rw [div]
      rcases lt_trichotomy s (32*a) with h | h | h
      · obtain ⟨pos,div⟩ := sb h
        simp [row,div,ne_of_lt h,pos,h.le,not_le_of_gt h]
      · have div := sa h.ge
        rw [div]
        simp [row,h]
      · have div := sa h.le
        simp [row,div,ne_of_gt h,h.le,not_le_of_gt h]
    · simp [row]
  have vertical : (s = 32*a ∧ (staircaseNorth x ⟨s/32,t/32⟩ = true ∨
      (t = 32*b ∧ 0 < t/32) ∧ staircaseNorth x ⟨s/32,t/32-1⟩ = true)) ↔
      (s = 32*a ∧ 32*b ≤ t ∧ staircaseNorth x ⟨a,b⟩ = true) ∨
      (s = 32*a ∧ t ≤ 32*b ∧ 0 < b ∧ staircaseNorth x ⟨a,b-1⟩ = true) := by
    by_cases column : s = 32*a
    · have div := sa (by omega)
      rw [div]
      rcases lt_trichotomy t (32*b) with h | h | h
      · obtain ⟨pos,div⟩ := tb h
        simp [column,div,ne_of_lt h,pos,h.le,not_le_of_gt h]
      · have div := ta h.ge
        rw [div]
        simp [column,h]
      · have div := ta h.le
        simp [column,div,ne_of_gt h,h.le,not_le_of_gt h]
    · simp [column]
  rw [horizontal,vertical]
  exact or_assoc

private theorem crossingTracks_outside (dx dy : ℤ) (outside : ¬(|dx| ≤ 8 ∧ |dy| ≤ 8)) :
    crossingTracks 8 (dx,dy) ↔ dx = 0 ∨ dy = 0 := by
  simp only [crossingTracks,southeastTrack,northwestTrack] at *
  have cases : dx < -8 ∨ 8 < dx ∨ dy < -8 ∨ 8 < dy := by
    simp only [abs_le] at outside
    omega
  omega

theorem widenedCrossing_chart (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b s t : Nat)
    (crosses : staircaseCrosses x ⟨a,b⟩ = true)
    (sxlo : 32*a ≤ s+15) (sxhi : s ≤ 32*a+15)
    (tylo : 32*b ≤ t+15) (tyhi : t ≤ 32*b+15) :
    widenedCrossing x ⟨s,t⟩ = true ↔
      crossingTracks 8 ((s : ℤ)-32*(a : ℤ),(t : ℤ)-32*(b : ℤ)) := by
  obtain ⟨east,north⟩ := Bool.and_eq_true_iff.mp crosses
  obtain ⟨west,south⟩ := (staircaseCrosses_correct x valid ⟨a,b⟩).mp crosses
  have westTrue := (staircaseWest_correct x valid ⟨a,b⟩).mpr west
  have southTrue := (staircaseSouth_correct x valid ⟨a,b⟩).mpr south
  have centerX : (s+16)/32 = a := by omega
  have centerY : (t+16)/32 = b := by omega
  unfold widenedCrossing
  dsimp only [routeScale,crossingRadius]
  simp only [Nat.reduceDiv,centerX,centerY,crosses,Nat.cast_ofNat]
  split
  · exact crossingTrackTest_correct _ _
  · rename_i outside
    change ¬(decide (_ ≤ (8 : ℤ)) && decide (_ ≤ (8 : ℤ)) && true) = true at outside
    simp only [Bool.and_true,Bool.and_eq_true_iff,decide_eq_true_eq] at outside
    rw [crossingTracks_outside _ _ outside, widenedTrack_chart x a b s t sxlo sxhi tylo tyhi]
    simp only [east,north,westTrue,southTrue,and_true]
    omega

theorem staircasePicture_crossing_template (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (i j : ℤ) (a b : Nat) (crosses : staircaseCrosses x ⟨a,b⟩ = true)
    (contact : ∃ p : ℤ × ℤ, i-2 ≤ p.1 ∧ p.1 ≤ i+4 ∧ j-2 ≤ p.2 ∧ p.2 ≤ j+4 ∧
      |p.1-32*(a : ℤ)| ≤ 8 ∧ |p.2-32*(b : ℤ)| ≤ 8) :
    ColorTemplate.at (staircasePicture x) i j ∈ interiorTemplates := by
  obtain ⟨⟨hitX,hitY⟩,hitL,hitR,hitB,hitT,hitNearX,hitNearY⟩ := contact
  obtain ⟨west,south⟩ := (staircaseCrosses_correct x valid ⟨a,b⟩).mp crosses
  have aPos : 0 < a := of_decide_eq_true (Bool.and_eq_true_iff.mp ((staircaseWest_correct x valid ⟨a,b⟩).mpr west)).1
  have bPos : 0 < b := of_decide_eq_true (Bool.and_eq_true_iff.mp ((staircaseSouth_correct x valid ⟨a,b⟩).mpr south)).1
  let centerX : ℤ := 32*(a : ℤ)
  let centerY : ℤ := 32*(b : ℤ)
  let window : StencilWindow := ⟨i-2-centerX,i+4-centerX,j-2-centerY,j+4-centerY⟩
  obtain ⟨shape,dx,dy,chart⟩ := crossingTracks_local 8 (by omega) window
    (by change i+4-centerX-(i-2-centerX) < 8; omega)
    (by change j+4-centerY-(j-2-centerY) < 8; omega)
  have agrees (s t : ℤ) (loS : i-2 ≤ s) (hiS : s ≤ i+4) (loT : j-2 ≤ t) (hiT : t ≤ j+4) :
      staircasePicture x (s,t) = idealTrack shape (s-(centerX+dx),t-(centerY+dy)) := by
    simp only [abs_le] at hitNearX hitNearY
    dsimp only at hitL hitR hitB hitT hitNearX hitNearY
    have s0 : 0 ≤ s := by omega
    have t0 : 0 ≤ t := by omega
    have nearSL : 32*a ≤ s.toNat+15 := by omega
    have nearSR : s.toNat ≤ 32*a+15 := by omega
    have nearTL : 32*b ≤ t.toNat+15 := by omega
    have nearTR : t.toNat ≤ 32*b+15 := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [staircasePicture,not_lt_of_ge s0,not_lt_of_ge t0,↓reduceIte]
    rw [widenedCrossing_chart x valid a b _ _ crosses nearSL nearSR nearTL nearTR,
      Int.toNat_of_nonneg s0,Int.toNat_of_nonneg t0]
    change crossingTracks 8 (s-centerX,t-centerY) ↔ _
    have point : window.Contains (s-centerX,t-centerY) := by
      change i-2-centerX ≤ s-centerX ∧ s-centerX ≤ i+4-centerX ∧
        j-2-centerY ≤ t-centerY ∧ t-centerY ≤ j+4-centerY
      omega
    simpa only [sub_sub] using chart (s-centerX,t-centerY) point
  rw [ColorTemplate.at_congr (other := fun p => idealTrack shape (p.1-(centerX+dx),p.2-(centerY+dy))) i j agrees]
  exact idealTrack_template_translated shape (centerX+dx) (centerY+dy) i j

end TFNP.MeteredSubdivision
