import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseGraph
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.CrossingStencil
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCrossing

/-! # Local queries to the widened staircase picture -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

def staircaseEast (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  horizontalStaircase (meteredGraph x) (meteredAddress x) (readMeteredAddress x) p ⟨p.x+1,p.y⟩

def staircaseNorth (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  verticalStaircase (meteredGraph x) (meteredAddress x) (readMeteredAddress x) p ⟨p.x,p.y+1⟩

def staircaseCrosses (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool := staircaseEast x p && staircaseNorth x p

def routeScale : Nat := 32
def crossingRadius : Nat := 8

def widenedTrack (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  let a := p.x/routeScale
  let b := p.y/routeScale
  let east := staircaseEast x ⟨a,b⟩ || (p.x%routeScale == 0 && 0 < a && staircaseEast x ⟨a-1,b⟩)
  let north := staircaseNorth x ⟨a,b⟩ || (p.y%routeScale == 0 && 0 < b && staircaseNorth x ⟨a,b-1⟩)
  (p.y%routeScale == 0 && east) || (p.x%routeScale == 0 && north)

def widenedCrossing (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  let center := ⟨(p.x+routeScale/2)/routeScale,(p.y+routeScale/2)/routeScale⟩
  let dx := (p.x : ℤ)-routeScale*(center.x : ℤ)
  let dy := (p.y : ℤ)-routeScale*(center.y : ℤ)
  if |dx| ≤ crossingRadius && |dy| ≤ crossingRadius && staircaseCrosses x center then
    crossingTrackTest crossingRadius (dx,dy)
  else widenedTrack x p

/-- Continue the first horizontal track to the left of the origin. The
continuation supplies the incoming arm of the known start at the boundary. -/
def staircasePicture (x : EndOfPotentialLine.Instance) (p : ℤ × ℤ) : Bool :=
  if p.1 < 0 then p.2 == 0
  else if p.2 < 0 then false
  else widenedCrossing x ⟨p.1.toNat,p.2.toNat⟩

private theorem staircaseEast_wires (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseEast x p = horizontalStaircase (meteredWireGraph x valid) (wireAddress x) (readWireAddress x) p ⟨p.x+1,p.y⟩ := by
  unfold staircaseEast horizontalStaircase
  rw [← readWireAddress_val x p.y]
  cases known : readWireAddress x p.y with
  | none => rfl
  | some tail =>
    simp only [Option.map_some,Option.bind_some]
    rw [← meteredWireGraph_next x valid tail]
    cases (meteredWireGraph x valid).next tail <;> rfl

private theorem staircaseNorth_wires (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseNorth x p = verticalStaircase (meteredWireGraph x valid) (wireAddress x) (readWireAddress x) p ⟨p.x,p.y+1⟩ := by
  unfold staircaseNorth verticalStaircase
  rw [← readWireAddress_val x p.x]
  cases known : readWireAddress x p.x with
  | none => rfl
  | some head =>
    simp only [Option.map_some,Option.bind_some]
    rw [← meteredWireGraph_prev x valid head]
    cases (meteredWireGraph x valid).prev head <;> rfl

theorem staircaseEast_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseEast x p = true ↔ eastArm (meteredWireGraph x valid) (wireAddress x) p := by
  let g := meteredWireGraph x valid
  have noVertical : verticalStaircase g (wireAddress x) (readWireAddress x) p ⟨p.x+1,p.y⟩ = false := by
    unfold verticalStaircase
    cases (readWireAddress x p.x).bind g.prev <;> simp
  have bridge := staircaseStep_query g (wireAddress x) (readWireAddress x)
    (readWireAddress_address x) (wireAddress_read x) p ⟨p.x+1,p.y⟩
  rw [noVertical,Bool.or_false,← staircaseEast_wires x valid p] at bridge
  rw [bridge]
  constructor
  · rintro ⟨a,b,edge,hor | vert⟩
    · exact ⟨a,b,edge,hor.1,hor.2.2.1,hor.2.2.2.2⟩
    · have same : p.x = wireAddress x b ∧ p.x+1 = wireAddress x b := ⟨vert.1,vert.2.1⟩
      omega
  · rintro ⟨a,b,edge,row,lo,hi⟩
    exact ⟨a,b,edge,Or.inl ⟨row,row,lo,rfl,hi⟩⟩

theorem staircaseNorth_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseNorth x p = true ↔ northArm (meteredWireGraph x valid) (wireAddress x) p := by
  let g := meteredWireGraph x valid
  have noHorizontal : horizontalStaircase g (wireAddress x) (readWireAddress x) p ⟨p.x,p.y+1⟩ = false := by
    unfold horizontalStaircase
    cases (readWireAddress x p.y).bind g.next <;> simp
  have bridge := staircaseStep_query g (wireAddress x) (readWireAddress x)
    (readWireAddress_address x) (wireAddress_read x) p ⟨p.x,p.y+1⟩
  rw [noHorizontal,Bool.false_or,← staircaseNorth_wires x valid p] at bridge
  rw [bridge]
  constructor
  · rintro ⟨a,b,edge,hor | vert⟩
    · have same : p.y = wireAddress x a ∧ p.y+1 = wireAddress x a := ⟨hor.1,hor.2.1⟩
      omega
    · exact ⟨a,b,edge,vert.1,vert.2.2.1,vert.2.2.2.2⟩
  · rintro ⟨a,b,edge,column,lo,hi⟩
    exact ⟨a,b,edge,Or.inr ⟨column,column,lo,rfl,hi⟩⟩

theorem staircaseCrosses_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    staircaseCrosses x p = true ↔ westArm (meteredWireGraph x valid) (wireAddress x) p ∧
      southArm (meteredWireGraph x valid) (wireAddress x) p := by
  unfold staircaseCrosses
  rw [Bool.and_eq_true_iff,staircaseEast_correct x valid,staircaseNorth_correct x valid]
  exact staircase_crossing_arms (meteredWireGraph x valid) (wireAddress x) (wireAddress_injective x) p

end TFNP.MeteredSubdivision
