import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseFloorValues

/-! # Steps near the left edge and the source's horizontal track -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

private theorem eastAtLeft (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head) (b : Nat) :
    staircaseEast x ⟨0,b⟩ = true ↔ b = 0 := by
  constructor
  · intro h
    obtain ⟨tail,target,edge,row,lo,hi⟩ := (staircaseEast_correct x valid _).mp h
    change b = wireAddress x tail at row
    change wireAddress x tail ≤ 0 at lo
    omega
  · rintro rfl
    exact (staircaseEast_floor x valid head start 0).mpr (firstVertex_positive x valid head start)

private theorem noNorth (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (b : Nat) :
    staircaseNorth x ⟨0,b⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨tail,head,edge,column,lo,hi⟩ := (staircaseNorth_correct x valid _).mp h
  change 0 = wireAddress x head at column
  omega

private theorem noSouth (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (b : Nat) :
    staircaseSouth x ⟨0,b⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨tail,head,edge,column,lo,hi⟩ := (staircaseSouth_correct x valid _).mp h
  have rises := wireAddress_increases x valid tail head edge
  change 0 = wireAddress x head at column
  omega

theorem staircasePicture_left (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (s t : ℤ) (near : s ≤ 15) : staircasePicture x (s,t) = (t == 0) := by
  by_cases s0 : 0 ≤ s
  · by_cases t0 : 0 ≤ t
    · have sd : s.toNat/32 = 0 := by omega
      have sc : (s.toNat+16)/32 = 0 := by omega
      have noCross (b : Nat) : staircaseCrosses x ⟨0,b⟩ = false := by
        simp only [staircaseCrosses,noNorth x valid,Bool.and_false]
      simp only [staircasePicture,not_lt_of_ge s0,not_lt_of_ge t0,↓reduceIte,widenedCrossing,routeScale,
        crossingRadius,Nat.reduceDiv,sc,noCross,Bool.and_false,Bool.false_eq_true]
      apply Bool.eq_iff_iff.mpr
      change ((t.toNat%32 == 0 && (staircaseEast x ⟨s.toNat/32,t.toNat/32⟩ ||
        (s.toNat%32 == 0 && 0 < s.toNat/32 && staircaseEast x ⟨s.toNat/32-1,t.toNat/32⟩))) ||
        (s.toNat%32 == 0 && (staircaseNorth x ⟨s.toNat/32,t.toNat/32⟩ ||
          (t.toNat%32 == 0 && 0 < t.toNat/32 && staircaseNorth x ⟨s.toNat/32,t.toNat/32-1⟩)))) = true ↔ _
      rw [sd]
      simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,noNorth x valid,
        eastAtLeft x valid head start,lt_self_iff_false,Bool.false_eq_true,and_false,or_false,false_and]
      omega
    · simp [staircasePicture,not_le.mp t0,beq_eq_false_iff_ne.mpr (ne_of_lt (not_le.mp t0))]
  · simp [staircasePicture,not_le.mp s0]

private theorem leftColor (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (head : MeteredVertex x)
    (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (i j : ℤ) (near : i ≤ 12) :
    staircaseColor (staircasePicture x) (i,j) =
      if j = 0 then .east
      else if j+1 = 0 then .north
      else if j-1 = 0 then .south
      else if j+2 = 0 then .west else .southwest := by
  have same : staircaseColor (staircasePicture x) (i,j) =
      staircaseColor (fun p => p.2 == 0) (i,j) := by
    simp (disch := omega) only [staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn,
      staircasePicture_left x valid head start]
    rfl
  exact same.trans (staircaseColor_horizontal 0 i j)

private theorem staircaseLeft_near_floor_x (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (px py : ℚ) (pxHi : px ≤ 1) (py0 : 0 ≤ py) (py1 : py ≤ 1) :
    (staircaseVelocity (staircasePicture x) px py).1 = 1-py := by
  let i := ⌊px⌋
  let a := px-(i : ℚ)
  have within : i ≤ 1 := by simpa using Int.floor_mono pxHi
  have a0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le px)
  have a1 : a ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [a,i]; linarith
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  change cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).displacement.1) px py = _
  have values := cartesianGrid_on (fun u v => (staircaseColor (staircasePicture x) (u,v)).displacement.1)
    i 0 a py a0 a1 py0 py1
  rw [xEq,Int.cast_zero,zero_add] at values
  rw [values]
  simp (disch := omega) [leftColor x valid head start,StaircaseColor.displacement,blend]
  ring

private theorem staircaseLeft_above_floor (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (head : MeteredVertex x) (start : (meteredWireGraph x valid).next (wireGraphStart x) = some head)
    (px py : ℚ) (pxHi : px ≤ 1) (pyLo : 1 ≤ py) :
    (staircaseVelocity (staircasePicture x) px py).2 = -1 ∧
      staircaseHeight (staircaseSide x) (staircasePicture x) px py = 2*(staircaseSide x : ℚ)-px-py := by
  let i := ⌊px⌋
  let j := ⌊py⌋
  let a := px-(i : ℚ)
  let b := py-(j : ℚ)
  have xWithin : i ≤ 1 := by simpa using Int.floor_mono pxHi
  have yWithin : 1 ≤ j := Int.le_floor.mpr (by simpa using pyLo)
  have a0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le px)
  have b0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le py)
  have a1 : a ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [a,i]; linarith
  have b1 : b ≤ 1 := by have h := Int.lt_floor_add_one py; dsimp only [b,j]; linarith
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  have yEq : (j : ℚ)+b = py := by dsimp only [b]; ring
  have kind (u v : ℤ) (left : u ≤ 12) (above : 1 ≤ v) :
      staircaseColor (staircasePicture x) (u,v) = if v-1 = 0 then .south else .southwest := by
    simp only [leftColor x valid head start u v left,ite_eq_right (by omega : v ≠ 0),
      ite_eq_right (by omega : v+1 ≠ 0),ite_eq_right (by omega : v+2 ≠ 0)]
  rw [← xEq,← yEq]
  constructor
  · change cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).displacement.2)
      ((i : ℚ)+a) ((j : ℚ)+b) = -1
    rw [cartesianGrid_on _ i j a b a0 a1 b0 b1]
    simp (disch := omega) only [kind]
    split <;> split <;> simp [StaircaseColor.displacement,blend] <;> ring
  · change cartesianGrid (fun u v => (staircaseColor (staircasePicture x) (u,v)).height
        (staircaseSide x) (u,v)) ((i : ℚ)+a) ((j : ℚ)+b) = _
    rw [cartesianGrid_on _ i j a b a0 a1 b0 b1]
    simp (disch := omega) only [kind]
    split <;> split <;> simp [StaircaseColor.height,blend] <;> ring

theorem staircaseLeft_clipped_gain (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (px py : ℚ)
    (inside : 0 ≤ px ∧ px ≤ staircaseSide x ∧ 0 ≤ py ∧ py ≤ staircaseSide x)
    (clips : px+staircaseStepSize (staircaseSide x)*(staircaseVelocity (staircasePicture x) px py).1 < 0) :
    let side := staircaseSide x
    let path := staircasePicture x
    let dest := staircaseAdvance side path px py
    staircaseStepSize side ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py := by
  let side := staircaseSide x
  let δ := staircaseStepSize side
  let path := staircasePicture x
  let d := staircaseVelocity path px py
  have δ0 := (staircaseStepSize_pos side).le
  have δ1 := staircaseStepSize_le_one side
  have minSpeed : -1 ≤ d.1 := (abs_le.mp (staircaseVelocity_bound path px py).1).1
  have small : px ≤ 1 := by
    have moved := mul_le_mul_of_nonneg_left minSpeed δ0
    linarith only [clips,moved,δ1]
  obtain ⟨head,edge⟩ := staircase_first_vertex x valid ready
  have higher : 1 ≤ py := by
    by_contra! atFloor
    have speed : d.1 = 1-py := staircaseLeft_near_floor_x x valid head edge px py small inside.2.2.1 atFloor.le
    have ordered := mul_nonneg δ0 (show 0 ≤ d.1 by linarith)
    linarith only [inside.1,ordered,clips]
  obtain ⟨south,start⟩ := staircaseLeft_above_floor x valid head edge px py small higher
  have shiftedNonneg : 0 ≤ py-δ := by linarith
  have shiftedSide : py-δ ≤ side := (sub_le_self _ δ0).trans inside.2.2.2
  have clippedX : staircaseClip side (px+δ*d.1) = 0 := by
    unfold staircaseClip
    exact max_eq_left ((min_le_right ..).trans clips.le)
  have clippedY : staircaseClip side (py+δ*d.2) = py-δ := by
    change d.2 = -1 at south
    rw [south,show py+δ*(-1) = py-δ by ring]
    simp only [staircaseClip,min_eq_right shiftedSide,max_eq_right shiftedNonneg]
  change δ ≤ staircaseHeight side path (staircaseAdvance side path px py).1
    (staircaseAdvance side path px py).2-staircaseHeight side path px py
  unfold staircaseAdvance
  dsimp only
  rw [clippedX,clippedY,start]
  have endValue := staircaseHeight_ge_background side path 0 (py-δ) le_rfl shiftedNonneg
  linarith only [endValue,inside.1]

end TFNP.MeteredSubdivision
