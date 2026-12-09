import TFNP.Reductions.EndOfLineToStrongSperner.PortArithmetic
import TFNP.Reductions.EndOfLineToStrongSperner.RawPortRays
import TFNP.Reductions.EndOfLineToStrongSperner.RouteBoundary

/-! # The outer arm of a crossing keeps the selected straight-track heading -/

namespace TFNP.PlanarPath

def Arm.outward (a : Arm) : Travel :=
  if a.vertical then (if a.positive then .north else .south) else if a.positive then .east else .west

def Arm.heading (a : Arm) (flow : Flow) : Travel :=
  if flow.isExit a then a.outward else a.outward.flip

def Travel.arm : Travel → Arm
  | .east => ⟨false,true⟩
  | .north => ⟨true,true⟩
  | .west => ⟨false,false⟩
  | .south => ⟨true,false⟩

theorem Travel.arm_outward (d : Travel) : d.arm.outward = d := by cases d <;> rfl

theorem Travel.arm_delta (d : Travel) : portDelta (.arm d.arm) = (d.dx,d.dy) := by cases d <;> rfl

theorem crossing_has_room (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (found : crossingFlow x p = some flow) : 0 < p.x ∧ 0 < p.y := by
  rcases p with ⟨u,v⟩
  constructor
  · change 0 < u
    by_contra! zero
    obtain rfl : u = 0 := by omega
    rw [crossingFlow_x_zero] at found
    contradiction
  · change 0 < v
    by_contra! zero
    obtain rfl : v = 0 := by omega
    rw [crossingFlow_y_zero] at found
    contradiction

theorem armPosition_move (p : GridPoint) (a : Arm) (px : 0 < p.x) (py : 0 < p.y) :
    a.outward.move p = some (portPosition p (.arm a)) := by
  apply travelMoves_of_delta
  have offset := portPosition_offset p (.arm a) px py
  rcases a with ⟨axis,side⟩
  cases axis <;> cases side <;> exact offset

theorem crossingArm_is_port (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x p = some flow) : rawToward x p (a.heading flow) (flow.isExit a) = true := by
  have ⟨horizontal,vertical⟩ := crossingFlow_tracks x p flow found
  rcases flow with ⟨h,v⟩
  rcases a with ⟨axis,side⟩
  cases h <;> cases v <;> cases axis <;> cases side <;>
    first | exact horizontal true | exact horizontal false | exact vertical true | exact vertical false

theorem crossingArm_step (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x p = some flow) :
    let q := portPosition p (.arm a)
    ∃ r, a.outward.move q = some r ∧ rawToward x q (a.heading flow) (flow.isExit a) = true := by
  obtain ⟨px,py⟩ := crossing_has_room x p flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x p flow found
  let q := portPosition p (.arm a)
  have first : a.outward.move p = some q := armPosition_move p a px py
  have offset := portPosition_offset p (.arm a) px py
  have next : ∃ r, a.outward.move q = some r := by
    rcases a with ⟨axis,side⟩
    cases axis <;> cases side
    · have qx : q.x ≠ 0 := by
        have x0 : (q.x : Int) = (p.x : Int)-1 := offset.1
        omega
      exact ⟨⟨q.x-1,q.y⟩,by
        change (if q.x = 0 then none else some (⟨q.x-1,q.y⟩ : GridPoint)) = _
        rw [ite_eq_right qx]⟩
    · exact ⟨⟨q.x+1,q.y⟩,rfl⟩
    · have qy : q.y ≠ 0 := by
        have y0 : (q.y : Int) = (p.y : Int)-1 := offset.2
        omega
      exact ⟨⟨q.x,q.y-1⟩,by
        change (if q.y = 0 then none else some (⟨q.x,q.y-1⟩ : GridPoint)) = _
        rw [ite_eq_right qy]⟩
    · exact ⟨⟨q.x,q.y+1⟩,rfl⟩
  obtain ⟨r,second⟩ := next
  have moves : (if flow.isExit a then a.heading flow else (a.heading flow).flip) = a.outward := by
    unfold Arm.heading
    cases flow.isExit a <;> cases a.outward <;> rfl
  exact ⟨r,second,rawToward_ray x p q r (a.heading flow) (flow.isExit a) hx hy px py
    (moves.symm ▸ first) (moves.symm ▸ second) (crossingArm_is_port x p flow a found)⟩

theorem crossingArm_external_heading (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x p = some flow) :
    let q := portPosition p (.arm a)
    routeHeading (x,q,flow.isExit a) = some (a.heading flow) := by
  obtain ⟨px,py⟩ := crossing_has_room x p flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x p flow found
  obtain ⟨_,_,edge⟩ := crossingArm_step x p flow a found
  let arm := CrossingPoint.arm a
  have chart := gridChart_port p arm px py hx hy
  have fromArm : crossingPort (portDelta arm).1 (portDelta arm).2 = arm := crossingPort_delta arm
  have around : ((portDelta arm).1 == 0 && (portDelta arm).2 == 0) = false := by
    rcases a with ⟨axis,side⟩
    cases axis <;> cases side <;> decide
  have external : (if flow.isExit a then advance flow arm else retreat flow arm) = none := by
    cases exit : flow.isExit a <;> simp [arm,advance,retreat,exit]
  dsimp only
  change routeHeading (x,portPosition p arm,flow.isExit a) = _
  unfold routeHeading
  simp only [chart,found,crossHeading,around,Bool.false_eq_true,↓reduceIte,fromArm,external]
  change (if rawToward x (portPosition p arm) (a.heading flow) (flow.isExit a) then some (a.heading flow) else none) = _
  rw [edge]
  rfl

theorem crossingArm_external_flag (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x p = some flow) (outgoing : Bool)
    (edge : rawToward x (portPosition p (.arm a)) (if outgoing then a.outward else a.outward.flip) outgoing = true) :
    outgoing = flow.isExit a := by
  obtain ⟨_,_,fixed⟩ := crossingArm_step x p flow a found
  change rawToward x (portPosition p (.arm a)) (a.heading flow) (flow.isExit a) = true at fixed
  cases exit : flow.isExit a <;> cases outgoing <;> try rfl
  · simp only [Arm.heading,exit,Bool.false_eq_true,↓reduceIte] at fixed
    have impossible := rawToward_opposite_flags x (portPosition p (.arm a)) a.outward edge
    rw [fixed] at impossible
    contradiction
  · simp only [Arm.heading,exit,↓reduceIte] at fixed
    have impossible := rawToward_opposite_flags x (portPosition p (.arm a)) a.outward fixed
    change rawToward x (portPosition p (.arm a)) a.outward.flip false = true at edge
    rw [edge] at impossible
    contradiction

end TFNP.PlanarPath
