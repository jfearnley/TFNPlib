import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircasePorts

/-! # A chart without a crossing or endpoint is a straight track or a turn -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

def portTrack (east north west south : Bool) (p : ℤ × ℤ) : Bool :=
  (east && p.2 == 0 && 0 ≤ p.1) || (west && p.2 == 0 && p.1 ≤ 0) ||
    (north && p.1 == 0 && 0 ≤ p.2) || (south && p.1 == 0 && p.2 ≤ 0)

theorem portTrack_template (east north west south : Bool)
    (balanced : (east || north) = (west || south))
    (outSimple : (east && north) = false) (inSimple : (west && south) = false) :
    ∃ shape : Fin 5, portTrack east north west south = idealTrack shape := by
  have candidates :
      (east = false ∧ north = false ∧ west = false ∧ south = false) ∨
      (east = true ∧ north = false ∧ west = true ∧ south = false) ∨
      (east = false ∧ north = true ∧ west = false ∧ south = true) ∨
      (east = false ∧ north = true ∧ west = true ∧ south = false) ∨
      (east = true ∧ north = false ∧ west = false ∧ south = true) := by
    cases east <;> cases north <;> cases west <;> cases south <;> simp_all
  rcases candidates with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨0,by funext p; rfl⟩
  · refine ⟨1,?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [portTrack,idealTrack]
    omega
  · refine ⟨2,?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [portTrack,idealTrack]
    omega
  · refine ⟨3,?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [portTrack,idealTrack]
    omega
  · refine ⟨4,?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [portTrack,idealTrack]
    omega

private theorem noNorthAtLeft (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (k : Nat) :
    staircaseNorth x ⟨0,k⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,b,edge,col,lo,hi⟩ := (staircaseNorth_correct x valid _).mp h
  change 0 = wireAddress x b at col
  omega

private theorem noSouthAtLeft (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (k : Nat) :
    staircaseSouth x ⟨0,k⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,b,edge,col,lo,hi⟩ := (staircaseSouth_correct x valid _).mp h
  exact (by
    have raises := wireAddress_increases x valid a b edge
    change 0 = wireAddress x b at col
    omega)

private theorem eastAtOrigin (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) : staircaseEast x ⟨0,0⟩ = true := by
  have h := staircase_ports_balance_or_endpoint x valid ready ⟨0,0⟩
  rcases h with same | ⟨a,v,atOrigin,notZero,_,_⟩
  · simpa [extendedWest,noNorthAtLeft x valid] using same
  · exact False.elim (notZero (congrArg GridPoint.x atOrigin).symm)

private theorem arrangeArms (row column eastSide westSide northSide southSide east north west south : Prop) :
    (row ∧ eastSide ∧ east ∨ row ∧ westSide ∧ west ∨
      column ∧ northSide ∧ north ∨ column ∧ southSide ∧ south) ↔
    (((east ∧ row) ∧ eastSide ∨ (west ∧ row) ∧ westSide) ∨ (north ∧ column) ∧ northSide) ∨
      (south ∧ column) ∧ southSide := by
  constructor
  · rintro (⟨r,a,e⟩ | ⟨r,a,w⟩ | ⟨c,a,n⟩ | ⟨c,a,s⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨⟨e,r⟩,a⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨w,r⟩,a⟩))
    · exact Or.inl (Or.inr ⟨⟨n,c⟩,a⟩)
    · exact Or.inr ⟨⟨s,c⟩,a⟩
  · rintro (((⟨⟨e,r⟩,a⟩ | ⟨⟨w,r⟩,a⟩) | ⟨⟨n,c⟩,a⟩) | ⟨⟨s,c⟩,a⟩)
    · exact Or.inl ⟨r,a,e⟩
    · exact Or.inr (Or.inl ⟨r,a,w⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c,a,n⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c,a,s⟩))

theorem staircasePicture_regular_chart (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (a b : Nat) (s t : ℤ)
    (noCrossing : staircaseCrosses x ⟨a,b⟩ = false)
    (nearX : |s-32*(a : ℤ)| ≤ 15) (nearY : |t-32*(b : ℤ)| ≤ 15) :
    staircasePicture x (s,t) = portTrack (staircaseEast x ⟨a,b⟩) (staircaseNorth x ⟨a,b⟩)
      (extendedWest x ⟨a,b⟩) (staircaseSouth x ⟨a,b⟩) (s-32*(a : ℤ),t-32*(b : ℤ)) := by
  rw [abs_le] at nearX nearY
  have westZero (k : Nat) : staircaseWest x ⟨0,k⟩ = false := rfl
  have southZero (k : Nat) : staircaseSouth x ⟨k,0⟩ = false := rfl
  by_cases s0 : 0 ≤ s
  · by_cases t0 : 0 ≤ t
    · have centerX : (s.toNat+16)/32 = a := by omega
      have centerY : (t.toNat+16)/32 = b := by omega
      have sxlo : 32*a ≤ s.toNat+15 := by omega
      have sxhi : s.toNat ≤ 32*a+15 := by omega
      have tylo : 32*b ≤ t.toNat+15 := by omega
      have tyhi : t.toNat ≤ 32*b+15 := by omega
      simp only [staircasePicture,not_lt_of_ge s0,not_lt_of_ge t0,↓reduceIte,widenedCrossing,
        routeScale,crossingRadius,Nat.reduceDiv,centerX,centerY,noCrossing,Bool.and_false,Bool.false_eq_true]
      apply Bool.eq_iff_iff.mpr
      rw [widenedTrack_chart x a b _ _ sxlo sxhi tylo tyhi]
      have sx : s.toNat = 32*a ↔ s = 32*(a : ℤ) := by omega
      have sl : s.toNat ≤ 32*a ↔ s ≤ 32*(a : ℤ) := by omega
      have sh : 32*a ≤ s.toNat ↔ 32*(a : ℤ) ≤ s := by omega
      have ty : t.toNat = 32*b ↔ t = 32*(b : ℤ) := by omega
      have tl : t.toNat ≤ 32*b ↔ t ≤ 32*(b : ℤ) := by omega
      have th : 32*b ≤ t.toNat ↔ 32*(b : ℤ) ≤ t := by omega
      simp only [portTrack,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,
        sub_eq_zero,sub_nonneg,sub_nonpos,sx,sl,sh,ty,tl,th]
      by_cases origin : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := origin
        simp [extendedWest,eastAtOrigin x valid ready,noNorthAtLeft x valid,southZero,westZero,s0]
        exact fun h _ => h
      · have west : extendedWest x ⟨a,b⟩ = staircaseWest x ⟨a,b⟩ := by
          simp only [extendedWest,Bool.or_eq_right_iff_imp,Bool.and_eq_true_iff,beq_iff_eq]
          exact fun h => (origin h).elim
        rw [west]
        exact arrangeArms _ _ _ _ _ _ _ _ _ _
    · have bZero : b = 0 := by omega
      subst b
      simp only [staircasePicture,not_lt_of_ge s0,not_le.mp t0,↓reduceIte,southZero,Int.natCast_zero,mul_zero,sub_zero]
      simp [portTrack,ne_of_lt (not_le.mp t0),t0]
  · have aZero : a = 0 := by omega
    subst a
    by_cases bZero : b = 0
    · subst b
      simp [staircasePicture,not_le.mp s0,portTrack,noNorthAtLeft x valid,noSouthAtLeft x valid,
        extendedWest,westZero,s0,(not_le.mp s0).le]
    · have notRow : t ≠ 0 := by omega
      simp [staircasePicture,not_le.mp s0,portTrack,noNorthAtLeft x valid,noSouthAtLeft x valid,
        extendedWest,westZero,s0,beq_eq_false_iff_ne.mpr bZero,beq_eq_false_iff_ne.mpr notRow]

end TFNP.MeteredSubdivision
