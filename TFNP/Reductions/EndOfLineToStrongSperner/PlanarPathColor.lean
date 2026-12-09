import TFNP.Reductions.EndOfLineToStrongSperner.SeparatedPlanarRoute

/-! # Color the scaled planar routes and join the distinguished source to the boundary -/

namespace TFNP.PlanarPath

open PTime.Encoding

def planarSide (x : EndOfLine.Instance) : Nat :=
  let n := vertexCount x
  20*(n+1)*(n+1)

def sourceBoundaryColor (x : EndOfLine.Instance) (p : GridPoint) : Option BrouwerColor :=
  if p.y == 0 then some .north
  else if p.x == 0 then some .east
  else if p.x == planarSide x || p.y == planarSide x then some .negative
  else if p.x == 1 then
    some (if p.y == 3 then .east else if p.y < 3 then .north else .negative)
  else none

def scaledPathColor (input : EndOfLine.Instance × GridPoint) : BrouwerColor :=
  let (x,p) := input
  match sourceBoundaryColor x p with
  | some color => color
  | none =>
    let (center,a,b) := gridChart p
    if center.x < 3 || center.y < 3 then .negative
    else
      let v : GridPoint := ⟨(center.x-3)/3,(center.y-3)/3⟩
      let incoming := if v.x == 0 && v.y == 0 then some Travel.east else routeHeading (x,v,false)
      let outgoing := routeHeading (x,v,true)
      stencilColor ((incoming,outgoing),a,b)

theorem scaledPathColor_bottom (x : EndOfLine.Instance) (k : Nat) :
    scaledPathColor (x,⟨k,0⟩) = .north := by
  simp [scaledPathColor,sourceBoundaryColor]

theorem scaledPathColor_left (x : EndOfLine.Instance) (k : Nat) (positive : 0 < k) :
    scaledPathColor (x,⟨0,k⟩) = .east := by
  simp [scaledPathColor,sourceBoundaryColor,positive.ne']

theorem scaledPathColor_right (x : EndOfLine.Instance) (k : Nat) (positive : 0 < k) :
    scaledPathColor (x,⟨planarSide x,k⟩) = .negative := by
  have side : 0 < planarSide x := by unfold planarSide; positivity
  simp [scaledPathColor,sourceBoundaryColor,positive.ne',side.ne']

theorem scaledPathColor_top (x : EndOfLine.Instance) (k : Nat) (positive : 0 < k) :
    scaledPathColor (x,⟨k,planarSide x⟩) = .negative := by
  have side : 0 < planarSide x := by unfold planarSide; positivity
  simp [scaledPathColor,sourceBoundaryColor,positive.ne',side.ne']

ptime_compile scaledPathColor

end TFNP.PlanarPath
