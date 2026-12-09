import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueryProgram

/-! # Read the colors required by a shifted arithmetic probe -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

def queryTrack (input : EndOfPotentialLine.Instance × GridPoint) : Bool :=
  let (x,p) := input
  let a := p.x/32
  let b := p.y/32
  let east := queryEast (x,⟨a,b⟩) || (p.x%32 == 0 && 0 < a && queryEast (x,⟨a-1,b⟩))
  let north := queryNorth (x,⟨a,b⟩) || (p.y%32 == 0 && 0 < b && queryNorth (x,⟨a,b-1⟩))
  (p.y%32 == 0 && east) || (p.x%32 == 0 && north)

theorem queryTrack_correct (x : EndOfPotentialLine.Instance) (p : GridPoint) :
    queryTrack (x,p) = widenedTrack x p := by
  unfold queryTrack widenedTrack
  simp only [queryEast_correct,queryNorth_correct,routeScale]
  rfl

def queryNorthwest (p : ℤ × ℤ) : Bool :=
  (p.2 == 0 && p.1 ≤ -8) || (p.1 == -8 && 0 ≤ p.2 && p.2 ≤ 8) ||
    (p.2 == 8 && -8 ≤ p.1 && p.1 ≤ 0) || (p.1 == 0 && 8 ≤ p.2)

theorem queryNorthwest_correct (p : ℤ × ℤ) : queryNorthwest p = true ↔ northwestTrack 8 p := by
  simp only [queryNorthwest,northwestTrack,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq]
  tauto

def queryWidened (input : EndOfPotentialLine.Instance × GridPoint) : Bool :=
  let (x,p) := input
  let center : GridPoint := ⟨(p.x+16)/32,(p.y+16)/32⟩
  let dx := (p.x : ℤ)-32*(center.x : ℤ)
  let dy := (p.y : ℤ)-32*(center.y : ℤ)
  if (-8 ≤ dx && dx ≤ 8) && (-8 ≤ dy && dy ≤ 8) && queryEast (x,center) && queryNorth (x,center) then
    queryNorthwest (dx,dy) || queryNorthwest (-dx,-dy)
  else queryTrack (x,p)

theorem queryWidened_correct (x : EndOfPotentialLine.Instance) (p : GridPoint) :
    queryWidened (x,p) = widenedCrossing x p := by
  let dx := (p.x : ℤ)-32*(((p.x+16)/32 : Nat) : ℤ)
  let dy := (p.y : ℤ)-32*(((p.y+16)/32 : Nat) : ℤ)
  let center : GridPoint := ⟨(p.x+16)/32,(p.y+16)/32⟩
  have guards :
      (((decide (-8 ≤ dx) && decide (dx ≤ 8)) && (decide (-8 ≤ dy) && decide (dy ≤ 8))) &&
        queryEast (x,center) && queryNorth (x,center)) =
      (decide (|dx| ≤ 8) && decide (|dy| ≤ 8) && staircaseCrosses x center) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,abs_le,queryEast_correct,queryNorth_correct,staircaseCrosses]
    tauto
  have tracks : (queryNorthwest (dx,dy) || queryNorthwest (-dx,-dy)) = crossingTrackTest 8 (dx,dy) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,queryNorthwest_correct,queryNorthwest_correct,crossingTrackTest_correct]
    exact Iff.rfl
  change (if ((-8 ≤ dx && dx ≤ 8) && (-8 ≤ dy && dy ≤ 8)) && queryEast (x,center) && queryNorth (x,center) then
    queryNorthwest (dx,dy) || queryNorthwest (-dx,-dy) else queryTrack (x,p)) =
    (if |dx| ≤ 8 && |dy| ≤ 8 && staircaseCrosses x center then crossingTrackTest 8 (dx,dy) else widenedTrack x p)
  rw [guards,tracks,queryTrack_correct]

def queryPicture (input : EndOfPotentialLine.Instance × (ℤ × ℤ)) : Bool :=
  let (x,p) := input
  if p.1 < 0 then p.2 == 0
  else if p.2 < 0 then false
  else queryWidened (x,⟨p.1.toNat,p.2.toNat⟩)

theorem queryPicture_correct (x : EndOfPotentialLine.Instance) (p : ℤ × ℤ) :
    queryPicture (x,p) = staircasePicture x p := by
  unfold queryPicture staircasePicture
  simp only [queryWidened_correct]

/-- One Boolean flag marks a high sample, and each signed coordinate of
the direction uses a positive bit and a negative bit. -/
def colorBits (color : StaircaseColor) : Bits :=
  match color with
  | .southwest => [false,false,true,false,true]
  | .south => [false,false,false,false,true]
  | .west => [false,false,true,false,false]
  | .east => [true,true,false,false,false]
  | .north => [true,false,false,true,false]

def queryColor (input : EndOfPotentialLine.Instance × (ℤ × ℤ)) : Bits :=
  let (x,p) := input
  let (i,j) := p
  if queryPicture (x,(i+1,j)) then colorBits .east
  else if queryPicture (x,(i,j+1)) then colorBits .north
  else if queryPicture (x,(i+1+1,j)) || queryPicture (x,(i+1,j-1)) then colorBits .south
  else if queryPicture (x,(i-1,j+1)) || queryPicture (x,(i,j+1+1)) then colorBits .west
  else if queryPicture (x,(i-1-1,j+2)) && queryPicture (x,(i-1,j+2)) &&
      queryPicture (x,(i-1,j+2+1)) then colorBits .west
  else if queryPicture (x,(i+2,j-1-1)) && queryPicture (x,(i+2,j-1)) &&
      queryPicture (x,(i+2+1,j-1)) then colorBits .south
  else colorBits .southwest

private theorem colorBits_branch (e n s w eTurn nTurn : Bool) :
    (if e then colorBits .east else if n then colorBits .north else if s then colorBits .south
      else if w then colorBits .west else if eTurn then colorBits .west else if nTurn then colorBits .south
      else colorBits .southwest) =
    colorBits (if e then .east else if n then .north else if s then .south
      else if w then .west else if eTurn then .west else if nTurn then .south else .southwest) := by
  cases e <;> cases n <;> cases s <;> cases w <;> cases eTurn <;> cases nTurn <;> rfl

theorem queryColor_correct (x : EndOfPotentialLine.Instance) (i j : ℤ) :
    queryColor (x,(i,j)) = colorBits (staircaseColor (staircasePicture x) (i,j)) := by
  unfold queryColor staircaseColor
  simp only [queryPicture_correct,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn]
  exact colorBits_branch _ _ _ _ _ _

def probeOffsets : List (ℤ × ℤ) :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)]

def queryStencilColors (input : EndOfPotentialLine.Instance × (ℤ × ℤ)) : Bits :=
  let (x,p) := input
  probeOffsets.flatMap fun offset => queryColor (x,(p.1+offset.1,p.2+offset.2))

theorem queryStencilColors_correct (x : EndOfPotentialLine.Instance) (i j : ℤ) :
    queryStencilColors (x,(i,j)) = probeOffsets.flatMap fun offset =>
      colorBits (staircaseColor (staircasePicture x) (i+offset.1,j+offset.2)) := by
  unfold queryStencilColors
  simp only [queryColor_correct]

theorem queryStencilColors_length (input : EndOfPotentialLine.Instance × (ℤ × ℤ)) :
    (queryStencilColors input).length = 45 := by
  rcases input with ⟨x,i,j⟩
  rw [queryStencilColors_correct]
  have length (color : StaircaseColor) : (colorBits color).length = 5 := by cases color <;> rfl
  rw [List.length_flatMap]
  simp [probeOffsets,length]

end TFNP.MeteredSubdivision
