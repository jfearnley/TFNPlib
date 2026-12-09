import TFNP.Reductions.EndOfLineToStrongSperner.ActivePlanarRoute
import TFNP.Reductions.EndOfLineToStrongSperner.PathColorStencil

/-! # Reroute each crossing using only adjacent grid queries -/

namespace TFNP.PlanarPath

open PTime.Encoding

def Travel.move (d : Travel) (p : GridPoint) : Option GridPoint :=
  match d with
  | .east => some ⟨p.x+1,p.y⟩
  | .north => some ⟨p.x,p.y+1⟩
  | .west => if p.x = 0 then none else some ⟨p.x-1,p.y⟩
  | .south => if p.y = 0 then none else some ⟨p.x,p.y-1⟩

def directionFrom (p q : GridPoint) : Travel :=
  if p.x < q.x then .east else if q.x < p.x then .west
  else if p.y < q.y then .north else .south

def travelDirections : List Travel := [.east,.north,.west,.south]

def rawToward (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool) : Bool :=
  let step := if outgoing then d else d.flip
  match step.move p with
  | none => false
  | some q => if outgoing then unseparatedRoute (x,p,q) else unseparatedRoute (x,q,p)

def rawHeading (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool) : Option Travel :=
  travelDirections.find? fun d => rawToward x p d outgoing

def gridChart (p : GridPoint) : GridPoint × Int × Int :=
  let x := 3*((p.x+1)/3)
  let y := 3*((p.y+1)/3)
  (⟨x,y⟩,(p.x : Int)-x,(p.y : Int)-y)

def crossingFlow (x : EndOfLine.Instance) (center : GridPoint) : Option Flow :=
  let east := rawToward x center .east true && rawToward x center .east false
  let west := rawToward x center .west true && rawToward x center .west false
  let north := rawToward x center .north true && rawToward x center .north false
  let south := rawToward x center .south true && rawToward x center .south false
  if (east || west) && (north || south) then some ⟨east,north⟩ else none

def crossingPort (a b : Int) : CrossingPoint :=
  if a == 0 then .arm ⟨true, b > 0⟩
  else if b == 0 then .arm ⟨false, a > 0⟩
  else .corner (a > 0) (b > 0)

def portDelta (port : CrossingPoint) : Int × Int :=
  match port with
  | .arm arm =>
    let d := if arm.positive then 1 else -1
    if arm.vertical then (0,d) else (d,0)
  | .corner east north => (if east then 1 else -1,if north then 1 else -1)

def portPosition (center : GridPoint) (port : CrossingPoint) : GridPoint :=
  let (a,b) := portDelta port
  ⟨((center.x : Int)+a).toNat,((center.y : Int)+b).toNat⟩

def crossHeading (x : EndOfLine.Instance) (p center : GridPoint) (a b : Int)
    (flow : Flow) (outgoing : Bool) : Option Travel :=
  if a == 0 && b == 0 then none
  else
    let port := crossingPort a b
    let choice := if outgoing then advance flow port else retreat flow port
    match choice with
    | some dest =>
      let q := portPosition center dest
      some (if outgoing then directionFrom p q else directionFrom q p)
    | none =>
      match port with
      | .arm arm =>
        let outward := if arm.vertical then (if arm.positive then Travel.north else .south)
          else if arm.positive then Travel.east else .west
        let d := if outgoing then outward else outward.flip
        if rawToward x p d outgoing then some d else none
      | .corner .. => none

def routeHeading (input : EndOfLine.Instance × GridPoint × Bool) : Option Travel :=
  let (x,p,outgoing) := input
  let (center,a,b) := gridChart p
  match crossingFlow x center with
  | none => rawHeading x p outgoing
  | some flow => crossHeading x p center a b flow outgoing

theorem gridChart_offsets (p : GridPoint) :
    let (_,a,b) := gridChart p;
    (-1 : Int) ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
  change -1 ≤ (p.x : Int)-(3*((p.x+1)/3) : Nat) ∧
    (p.x : Int)-(3*((p.x+1)/3) : Nat) ≤ 1 ∧
    -1 ≤ (p.y : Int)-(3*((p.y+1)/3) : Nat) ∧
    (p.y : Int)-(3*((p.y+1)/3) : Nat) ≤ 1
  omega

ptime_compile routeHeading

end TFNP.PlanarPath
