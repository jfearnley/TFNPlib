import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseNeighborhood

/-! # The lower strip follows the first horizontal track and its upward turn -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

theorem staircase_first_vertex (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) :
    ∃ head, (meteredWireGraph x valid).next (wireGraphStart x) = some head := by
  have next := (wireGraphStart_ready x valid ready).2
  cases same : (meteredWireGraph x valid).next (wireGraphStart x) with
  | none => simp [same] at next
  | some head => exact ⟨head,rfl⟩

theorem firstVertex_positive (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (edge : (meteredWireGraph x valid).next (wireGraphStart x) = some head) : 0 < wireAddress x head := by
  have rises := wireAddress_increases x valid (wireGraphStart x) head edge
  rwa [wireGraphStart_address x valid] at rises

private theorem fromZero (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head tail target : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (address : wireAddress x tail = 0) (edge : (meteredWireGraph x valid).next tail = some target) :
    tail = wireGraphStart x ∧ target = head := by
  have same : tail = wireGraphStart x :=
    wireAddress_injective x (address.trans (wireGraphStart_address x valid).symm)
  exact ⟨same,Option.some.inj (edge.symm.trans (same ▸ start))⟩

theorem staircaseEast_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head) (a : Nat) :
    staircaseEast x ⟨a,0⟩ = true ↔ a < wireAddress x head := by
  rw [staircaseEast_correct x valid]
  constructor
  · rintro ⟨tail,target,edge,row,_,hi⟩
    have eq := (fromZero x valid head tail target start row.symm edge).2
    exact eq ▸ hi
  · intro hi
    exact ⟨wireGraphStart x,head,start,(wireGraphStart_address x valid).symm,
      by rw [wireGraphStart_address x valid]; omega,hi⟩

theorem staircaseWest_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head) (a : Nat) :
    staircaseWest x ⟨a,0⟩ = true ↔ 0 < a ∧ a ≤ wireAddress x head := by
  rw [staircaseWest_correct x valid]
  constructor
  · rintro ⟨tail,target,edge,row,lo,hi⟩
    have ⟨tailEq,targetEq⟩ := fromZero x valid head tail target start row.symm edge
    rw [tailEq,wireGraphStart_address x valid] at lo
    exact ⟨lo,targetEq ▸ hi⟩
  · rintro ⟨lo,hi⟩
    exact ⟨wireGraphStart x,head,start,(wireGraphStart_address x valid).symm,
      by rw [wireGraphStart_address x valid]; exact lo,hi⟩

theorem staircaseNorth_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head) (a : Nat) :
    staircaseNorth x ⟨a,0⟩ = true ↔ a = wireAddress x head := by
  rw [staircaseNorth_correct x valid]
  constructor
  · rintro ⟨tail,target,edge,col,lo,_⟩
    have tailZero : wireAddress x tail = 0 := Nat.eq_zero_of_le_zero lo
    have eq := (fromZero x valid head tail target start tailZero edge).2
    exact eq ▸ col
  · intro col
    exact ⟨wireGraphStart x,head,start,col,by rw [wireGraphStart_address x valid],
      firstVertex_positive x valid head start⟩

theorem staircaseSouth_floor (x : EndOfPotentialLine.Instance) (a : Nat) :
    staircaseSouth x ⟨a,0⟩ = false := rfl

private theorem crosses_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : Nat) :
    staircaseCrosses x ⟨a,0⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hSouth := (staircaseSouth_correct x valid _).mpr ((staircaseCrosses_correct x valid _).mp h).2
  simp [staircaseSouth_floor] at hSouth

theorem staircasePicture_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (s t : ℤ) (low : t ≤ 15) :
    staircasePicture x (s,t) = idealTrack 3 (s-32*(wireAddress x head : ℤ),t) := by
  have ahead := firstVertex_positive x valid head start
  by_cases s0 : 0 ≤ s
  · by_cases t0 : 0 ≤ t
    · let a := s.toNat/32
      let cap := wireAddress x head
      have td : t.toNat/32 = 0 := by omega
      have tc : (t.toNat+16)/32 = 0 := by omega
      have tm : t.toNat%32 = 0 ↔ t = 0 := by omega
      simp only [staircasePicture,not_lt_of_ge s0,not_lt_of_ge t0,↓reduceIte,widenedCrossing,
        routeScale,crossingRadius,Nat.reduceDiv,tc,crosses_floor x valid,Bool.and_false,Bool.false_eq_true]
      apply Bool.eq_iff_iff.mpr
      change ((t.toNat%32 == 0 && (staircaseEast x ⟨a,t.toNat/32⟩ ||
        (s.toNat%32 == 0 && 0 < a && staircaseEast x ⟨a-1,t.toNat/32⟩))) ||
        (s.toNat%32 == 0 && (staircaseNorth x ⟨a,t.toNat/32⟩ ||
          (t.toNat%32 == 0 && 0 < t.toNat/32 && staircaseNorth x ⟨a,t.toNat/32-1⟩)))) = true ↔ _
      rw [td]
      simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,tm,
        staircaseEast_floor x valid head start,staircaseNorth_floor x valid head start,
        lt_self_iff_false,and_false,false_and,or_false,idealTrack,sub_nonpos,sub_eq_zero]
      dsimp only [a]
      omega
    · simp [staircasePicture,not_le.mp t0,idealTrack,ne_of_lt (not_le.mp t0),t0]
  · have before : s-32*(wireAddress x head : ℤ) ≤ 0 := by omega
    have different : s-32*(wireAddress x head : ℤ) ≠ 0 := by omega
    simp [staircasePicture,not_le.mp s0,idealTrack,before,different]
    exact Bool.eq_iff_iff.mpr (by simp)

end TFNP.MeteredSubdivision
