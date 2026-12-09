import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.RegularStaircaseChart

/-! # Grid cells have an interior template or a recoverable nearby endpoint -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

def cellWindow (i j : ℤ) : StencilWindow := ⟨i-2,i+4,j-2,j+4⟩

def CrossingContact (x : EndOfPotentialLine.Instance) (window : StencilWindow) : Prop :=
  ∃ a b : Nat, staircaseCrosses x ⟨a,b⟩ = true ∧ ∃ p : ℤ × ℤ, window.Contains p ∧
    |p.1-32*(a : ℤ)| ≤ 8 ∧ |p.2-32*(b : ℤ)| ≤ 8

private theorem widenedCrossing_away (x : EndOfPotentialLine.Instance) (w : StencilWindow)
    (noContact : ¬CrossingContact x w) (s t : Nat) (near : w.Contains (s,t)) :
    widenedCrossing x ⟨s,t⟩ = widenedTrack x ⟨s,t⟩ := by
  unfold widenedCrossing
  dsimp only
  split
  · rename_i hit
    have active : |(s : ℤ)-32*(((s+16)/32 : Nat) : ℤ)| ≤ 8 ∧
        |(t : ℤ)-32*(((t+16)/32 : Nat) : ℤ)| ≤ 8 ∧
        staircaseCrosses x ⟨(s+16)/32,(t+16)/32⟩ = true := by
      have raw := Bool.and_eq_true_iff.mp hit
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp raw.1).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp raw.1).2,raw.2⟩
    exact (noContact ⟨_,_,active.2.2,(s,t),near,active.1,active.2.1⟩).elim
  · rfl

private theorem picture_away_of_nonneg (x : EndOfPotentialLine.Instance) (w : StencilWindow)
    (noContact : ¬CrossingContact x w) (s t : ℤ) (near : w.Contains (s,t)) (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
    staircasePicture x (s,t) = widenedTrack x ⟨s.toNat,t.toNat⟩ := by
  simp only [staircasePicture,not_lt_of_ge s0,not_lt_of_ge t0,↓reduceIte]
  exact widenedCrossing_away x w noContact s.toNat t.toNat
    (by simpa only [Int.toNat_of_nonneg s0,Int.toNat_of_nonneg t0] using near)

private theorem axisWindow (i : ℤ) (i0 : 0 ≤ i) :
    (∃ a : Nat, i-2 ≤ 32*(a : ℤ) ∧ 32*(a : ℤ) ≤ i+4) ∨
      (∃ a : Nat, 32*(a : ℤ) < i-2 ∧ i+4 < 32*((a : ℤ)+1)) := by
  let a := (i+4).toNat/32
  have hi : 32*(a : ℤ) ≤ i+4 := by dsimp only [a]; omega
  have next : i+4 < 32*((a : ℤ)+1) := by dsimp only [a]; omega
  rcases le_or_gt (i-2) (32*(a : ℤ)) with meets | between
  · exact Or.inl ⟨a,meets,hi⟩
  · exact Or.inr ⟨a,between,next⟩

private theorem gridLine_inWindow (i s : ℤ) (a : Nat)
    (axisLo : i-2 ≤ 32*(a : ℤ)) (axisHi : 32*(a : ℤ) ≤ i+4)
    (lo : i-2 ≤ s) (hi : s ≤ i+4) (nonneg : 0 ≤ s) :
    s.toNat%32 = 0 ↔ s = 32*(a : ℤ) := by
  omega

private theorem gridGap_inWindow (i s : ℤ) (a : Nat)
    (axisLo : 32*(a : ℤ) < i-2) (axisHi : i+4 < 32*((a : ℤ)+1))
    (lo : i-2 ≤ s) (hi : s ≤ i+4) :
    0 < s ∧ s.toNat/32 = a ∧ s.toNat%32 ≠ 0 := by
  omega

private theorem horizontalGap (x : EndOfPotentialLine.Instance) (i j s t : ℤ) (a b : Nat)
    (xGap : 32*(a : ℤ) < i-2 ∧ i+4 < 32*((a : ℤ)+1))
    (yLine : j-2 ≤ 32*(b : ℤ) ∧ 32*(b : ℤ) ≤ j+4)
    (noContact : ¬CrossingContact x (cellWindow i j)) (near : (cellWindow i j).Contains (s,t)) :
    staircasePicture x (s,t) = (t == 32*(b : ℤ) && staircaseEast x ⟨a,b⟩) := by
  obtain ⟨sLo,sHi,tLo,tHi⟩ := near
  have ⟨s0,sDiv,sMod⟩ := gridGap_inWindow i s a xGap.1 xGap.2 sLo sHi
  by_cases t0 : 0 ≤ t
  · rw [picture_away_of_nonneg x _ noContact s t ⟨sLo,sHi,tLo,tHi⟩ s0.le t0]
    change ((t.toNat%32 == 0 && (staircaseEast x ⟨s.toNat/32,t.toNat/32⟩ ||
      (s.toNat%32 == 0 && 0 < s.toNat/32 && staircaseEast x ⟨s.toNat/32-1,t.toNat/32⟩))) ||
      (s.toNat%32 == 0 && _)) = _
    rw [beq_eq_false_iff_ne.mpr sMod]
    simp only [Bool.false_and,Bool.or_false,sDiv]
    by_cases on : t = 32*(b : ℤ)
    · have tDiv : t.toNat/32 = b := by omega
      have tMod : t.toNat%32 = 0 := (gridLine_inWindow j t b yLine.1 yLine.2 tLo tHi t0).mpr on
      rw [tDiv,tMod,on]
      simp
    · have tMod : t.toNat%32 ≠ 0 := fun m => on ((gridLine_inWindow j t b yLine.1 yLine.2 tLo tHi t0).mp m)
      simp [beq_eq_false_iff_ne.mpr on,beq_eq_false_iff_ne.mpr tMod]
  · have notLine : t ≠ 32*(b : ℤ) := by omega
    simp [staircasePicture,s0.le,not_le.mp t0,beq_eq_false_iff_ne.mpr notLine]

private theorem verticalGap (x : EndOfPotentialLine.Instance) (i j s t : ℤ) (a b : Nat)
    (xLine : i-2 ≤ 32*(a : ℤ) ∧ 32*(a : ℤ) ≤ i+4)
    (yGap : 32*(b : ℤ) < j-2 ∧ j+4 < 32*((b : ℤ)+1))
    (noContact : ¬CrossingContact x (cellWindow i j)) (near : (cellWindow i j).Contains (s,t)) :
    staircasePicture x (s,t) = (s == 32*(a : ℤ) && staircaseNorth x ⟨a,b⟩) := by
  obtain ⟨sLo,sHi,tLo,tHi⟩ := near
  have ⟨t0,tDiv,tMod⟩ := gridGap_inWindow j t b yGap.1 yGap.2 tLo tHi
  by_cases s0 : 0 ≤ s
  · rw [picture_away_of_nonneg x _ noContact s t ⟨sLo,sHi,tLo,tHi⟩ s0 t0.le]
    change ((t.toNat%32 == 0 && _) || (s.toNat%32 == 0 &&
      (staircaseNorth x ⟨s.toNat/32,t.toNat/32⟩ ||
        (t.toNat%32 == 0 && 0 < t.toNat/32 && staircaseNorth x ⟨s.toNat/32,t.toNat/32-1⟩)))) = _
    rw [beq_eq_false_iff_ne.mpr tMod]
    simp only [Bool.false_and,Bool.false_or,Bool.or_false,tDiv]
    by_cases on : s = 32*(a : ℤ)
    · have sDiv : s.toNat/32 = a := by omega
      have sMod : s.toNat%32 = 0 := (gridLine_inWindow i s a xLine.1 xLine.2 sLo sHi s0).mpr on
      rw [sDiv,sMod,on]
      simp
    · have sMod : s.toNat%32 ≠ 0 := fun m => on ((gridLine_inWindow i s a xLine.1 xLine.2 sLo sHi s0).mp m)
      simp [beq_eq_false_iff_ne.mpr on,beq_eq_false_iff_ne.mpr sMod]
  · have notLine : s ≠ 32*(a : ℤ) := by omega
    simp [staircasePicture,not_le.mp s0,t0.ne',beq_eq_false_iff_ne.mpr notLine]

private theorem emptyGap (x : EndOfPotentialLine.Instance) (i j s t : ℤ) (a b : Nat)
    (xGap : 32*(a : ℤ) < i-2 ∧ i+4 < 32*((a : ℤ)+1))
    (yGap : 32*(b : ℤ) < j-2 ∧ j+4 < 32*((b : ℤ)+1))
    (noContact : ¬CrossingContact x (cellWindow i j)) (near : (cellWindow i j).Contains (s,t)) :
    staircasePicture x (s,t) = false := by
  obtain ⟨sLo,sHi,tLo,tHi⟩ := near
  have ⟨s0,_,sMod⟩ := gridGap_inWindow i s a xGap.1 xGap.2 sLo sHi
  have ⟨t0,_,tMod⟩ := gridGap_inWindow j t b yGap.1 yGap.2 tLo tHi
  rw [picture_away_of_nonneg x _ noContact s t ⟨sLo,sHi,tLo,tHi⟩ s0.le t0.le]
  change ((t.toNat%32 == 0 && _) || (s.toNat%32 == 0 && _)) = false
  simp [beq_eq_false_iff_ne.mpr sMod,beq_eq_false_iff_ne.mpr tMod]

theorem staircase_neighborhood (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (i j : ℤ) (i0 : 0 ≤ i) (j0 : 0 ≤ j) :
    ColorTemplate.at (staircasePicture x) i j ∈ interiorTemplates ∨
      ∃ a v, 0 < a ∧ readWireAddress x a = some v ∧
        (cellWindow i j).Contains (32*(a : ℤ),32*(a : ℤ)) ∧
        EndOfPotentialLine.IsSolution x (readIncreasingEndpoint x (vertexWires v.val)) := by
  by_cases contact : CrossingContact x (cellWindow i j)
  · obtain ⟨a,b,active,p,loc,dx,dy⟩ := contact
    exact Or.inl (staircasePicture_crossing_template x valid i j a b active
      ⟨p,loc.1,loc.2.1,loc.2.2.1,loc.2.2.2,dx,dy⟩)
  · have template (shape : Fin 5) (a b : ℤ)
        (agrees : ∀ s t : ℤ, (cellWindow i j).Contains (s,t) →
          staircasePicture x (s,t) = idealTrack shape (s-a,t-b)) :
        ColorTemplate.at (staircasePicture x) i j ∈ interiorTemplates := by
      rw [ColorTemplate.at_congr (other := fun p => idealTrack shape (p.1-a,p.2-b)) i j
        (fun s t sl sh tl th => agrees s t ⟨sl,sh,tl,th⟩)]
      exact idealTrack_template_translated shape a b i j
    rcases axisWindow i i0 with ⟨a,xLine⟩ | ⟨a,xGap⟩ <;>
      rcases axisWindow j j0 with ⟨b,yLine⟩ | ⟨b,yGap⟩
    · have noCross : staircaseCrosses x ⟨a,b⟩ = false := by
        apply Bool.eq_false_iff.mpr
        intro crosses
        exact contact ⟨a,b,crosses,(32*(a : ℤ),32*(b : ℤ)),⟨xLine.1,xLine.2,yLine.1,yLine.2⟩,
          by simp,by simp⟩
      rcases staircase_ports_balance_or_endpoint x valid ready ⟨a,b⟩ with balance | ⟨k,v,same,k0,read,solves⟩
      · have incoming : (extendedWest x ⟨a,b⟩ && staircaseSouth x ⟨a,b⟩) = false := by
          apply Bool.eq_false_iff.mpr
          rintro entered
          obtain ⟨west,south⟩ := Bool.and_eq_true_iff.mp entered
          have southArm := (staircaseSouth_correct x valid _).mp south
          obtain ⟨tail,head,edge,col,lo,hi⟩ := southArm
          have bPos : b ≠ 0 := by dsimp only at lo; omega
          have realWest : staircaseWest x ⟨a,b⟩ = true := by simpa [extendedWest,bPos] using west
          have crossing := (staircaseCrosses_correct x valid ⟨a,b⟩).mpr
            ⟨(staircaseWest_correct x valid _).mp realWest, (staircaseSouth_correct x valid _).mp south⟩
          simp [noCross] at crossing
        obtain ⟨shape,ideal⟩ := portTrack_template _ _ _ _ balance noCross incoming
        refine Or.inl (template shape (32*(a : ℤ)) (32*(b : ℤ)) fun s t near => ?_)
        obtain ⟨sl,sh,tl,th⟩ := near
        simp only [cellWindow] at sl sh tl th
        have nearX : |s-32*(a : ℤ)| ≤ 15 := by rw [abs_le]; omega
        have nearY : |t-32*(b : ℤ)| ≤ 15 := by rw [abs_le]; omega
        rw [staircasePicture_regular_chart x valid ready a b s t noCross nearX nearY,ideal]
      · have ax : a = k := congrArg GridPoint.x same
        have by_ : b = k := congrArg GridPoint.y same
        subst a b
        exact Or.inr ⟨k,v,Nat.pos_of_ne_zero k0,read,⟨xLine.1,xLine.2,yLine.1,yLine.2⟩,solves⟩
    · left
      cases h : staircaseNorth x ⟨a,b⟩
      · exact template 0 0 0 (fun s t near => by rw [verticalGap x i j s t a b xLine yGap contact near,h,Bool.and_false]; rfl)
      · exact template 2 (32*(a : ℤ)) 0 (fun s t near => by
          rw [verticalGap x i j s t a b xLine yGap contact near,h,Bool.and_true]
          apply Bool.eq_iff_iff.mpr
          simp only [idealTrack,beq_iff_eq,sub_eq_zero])
    · left
      cases h : staircaseEast x ⟨a,b⟩
      · exact template 0 0 0 (fun s t near => by rw [horizontalGap x i j s t a b xGap yLine contact near,h,Bool.and_false]; rfl)
      · exact template 1 0 (32*(b : ℤ)) (fun s t near => by
          rw [horizontalGap x i j s t a b xGap yLine contact near,h,Bool.and_true]
          apply Bool.eq_iff_iff.mpr
          simp only [idealTrack,beq_iff_eq,sub_eq_zero])
    · exact Or.inl (template 0 0 0 fun s t near => emptyGap x i j s t a b xGap yGap contact near)

end TFNP.MeteredSubdivision
