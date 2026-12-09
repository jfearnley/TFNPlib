import TFNP.Reductions.EndOfLineToStrongSperner.ChartArithmetic

/-! # Crossing ports have exact grid coordinates inside their chart -/

namespace TFNP.PlanarPath

private theorem delta_range (port : CrossingPoint) :
    (-1 : Int) ≤ (portDelta port).1 ∧ (portDelta port).1 ≤ 1 ∧
      -1 ≤ (portDelta port).2 ∧ (portDelta port).2 ≤ 1 := by
  rcases port with ⟨⟨u,v⟩⟩ | ⟨u,v⟩ <;> cases u <;> cases v <;> decide

private theorem delta_noncenter (port : CrossingPoint) : ¬((portDelta port).1 = 0 ∧ (portDelta port).2 = 0) := by
  rcases port with ⟨⟨u,v⟩⟩ | ⟨u,v⟩ <;> cases u <;> cases v <;> decide

theorem crossingPort_delta (port : CrossingPoint) : crossingPort (portDelta port).1 (portDelta port).2 = port := by
  rcases port with ⟨⟨u,v⟩⟩ | ⟨u,v⟩ <;> cases u <;> cases v <;> decide

theorem portPosition_offset (center : GridPoint) (port : CrossingPoint) (px : 0 < center.x) (py : 0 < center.y) :
    ((portPosition center port).x : Int) = (center.x : Int)+(portDelta port).1 ∧
    ((portPosition center port).y : Int) = (center.y : Int)+(portDelta port).2 := by
  have within := delta_range port
  change ((Int.toNat ((center.x : Int)+(portDelta port).1) : Nat) : Int) = _ ∧
    ((Int.toNat ((center.y : Int)+(portDelta port).2) : Nat) : Int) = _
  exact ⟨Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)⟩

theorem gridChart_port (center : GridPoint) (port : CrossingPoint)
    (px : 0 < center.x) (py : 0 < center.y) (hx : center.x%3 = 0) (hy : center.y%3 = 0) :
    gridChart (portPosition center port) = (center,(portDelta port).1,(portDelta port).2) := by
  have inside := delta_range port
  have sound := portPosition_offset center port px py
  exact gridChart_of_offsets _ _ _ _ hx hy ⟨inside.1,inside.2.1⟩ inside.2.2 sound.1 sound.2

def offsetHeading (p q : CrossingPoint) : Travel :=
  if (portDelta p).1 < (portDelta q).1 then .east else if (portDelta q).1 < (portDelta p).1 then .west
  else if (portDelta p).2 < (portDelta q).2 then .north else .south

theorem portDirection_offset (center : GridPoint) (p q : CrossingPoint) (px : 0 < center.x) (py : 0 < center.y) :
    directionFrom (portPosition center p) (portPosition center q) = offsetHeading p q := by
  have here := portPosition_offset center p px py
  have there := portPosition_offset center q px py
  have east : (portPosition center p).x < (portPosition center q).x ↔ (portDelta p).1 < (portDelta q).1 := by omega
  have west : (portPosition center q).x < (portPosition center p).x ↔ (portDelta q).1 < (portDelta p).1 := by omega
  have north : (portPosition center p).y < (portPosition center q).y ↔ (portDelta p).2 < (portDelta q).2 := by omega
  unfold directionFrom offsetHeading
  simp only [east,west,north]

private theorem offsetHeading_moves (flow : Flow) (p q : CrossingPoint)
    (edge : advance flow p = some q) :
    (portDelta q).1 = (portDelta p).1+(offsetHeading p q).dx ∧
      (portDelta q).2 = (portDelta p).2+(offsetHeading p q).dy := by
  rcases flow with ⟨h,v⟩
  rcases p with ⟨⟨a,b⟩⟩ | ⟨a,b⟩ <;> rcases q with ⟨⟨c,d⟩⟩ | ⟨c,d⟩ <;>
    cases h <;> cases v <;> cases a <;> cases b <;> cases c <;> cases d <;>
    first | decide | cases edge

theorem travelMoves_of_delta (u v : GridPoint) (direction : Travel)
    (xy : (v.x : Int) = (u.x : Int)+direction.dx ∧ (v.y : Int) = (u.y : Int)+direction.dy) :
    direction.move u = some v := by
  have point (w : GridPoint) (x : w.x = v.x) (y : w.y = v.y) : w = v := by
    cases w
    cases v
    exact (GridPoint.mk.injEq ..).mpr ⟨x,y⟩
  cases direction <;> simp only [Travel.dx,Travel.dy] at xy
  · change (v.x : Int) = (u.x : Int)+1 ∧ (v.y : Int) = u.y at xy
    exact congrArg some (point _ (by change u.x+1 = v.x; omega)
      (by change u.y = v.y; omega))
  · change (v.x : Int) = u.x ∧ (v.y : Int) = (u.y : Int)+1 at xy
    exact congrArg some (point _ (by change u.x = v.x; omega)
      (by change u.y+1 = v.y; omega))
  · change (v.x : Int) = (u.x : Int)-1 ∧ (v.y : Int) = u.y at xy
    have nonzero : u.x ≠ 0 := by omega
    rw [Travel.move,ite_eq_right nonzero]
    exact congrArg some (point _ (by change u.x-1 = v.x; omega) (by change u.y = v.y; omega))
  · change (v.x : Int) = u.x ∧ (v.y : Int) = (u.y : Int)-1 at xy
    have nonzero : u.y ≠ 0 := by omega
    rw [Travel.move,ite_eq_right nonzero]
    exact congrArg some (point _ (by change u.x = v.x; omega) (by change u.y-1 = v.y; omega))

theorem travelMoves_delta (u v : GridPoint) (direction : Travel) (moves : direction.move u = some v) :
    (v.x : Int) = (u.x : Int)+direction.dx ∧ (v.y : Int) = (u.y : Int)+direction.dy := by
  cases direction
  · change some ⟨u.x+1,u.y⟩ = some v at moves
    obtain rfl := (Option.some.inj moves).symm
    simp [Travel.dx,Travel.dy]
  · change some ⟨u.x,u.y+1⟩ = some v at moves
    obtain rfl := (Option.some.inj moves).symm
    simp [Travel.dx,Travel.dy]
  · change (if u.x = 0 then none else some ⟨u.x-1,u.y⟩) = some v at moves
    split at moves
    · contradiction
    · obtain rfl := (Option.some.inj moves).symm
      change (↑(u.x-1) : Int) = (u.x : Int)-1 ∧ (u.y : Int) = u.y
      omega
  · change (if u.y = 0 then none else some ⟨u.x,u.y-1⟩) = some v at moves
    split at moves
    · contradiction
    · obtain rfl := (Option.some.inj moves).symm
      change (u.x : Int) = u.x ∧ (↑(u.y-1) : Int) = (u.y : Int)-1
      omega

theorem portStep_moves (center : GridPoint) (flow : Flow) (p q : CrossingPoint)
    (px : 0 < center.x) (py : 0 < center.y) (edge : advance flow p = some q) :
    let entry := portPosition center p
    let exit := portPosition center q
    (directionFrom entry exit).move entry = some exit := by
  have h := offsetHeading_moves flow p q edge
  have here := portPosition_offset center p px py
  have there := portPosition_offset center q px py
  dsimp only
  rw [portDirection_offset _ _ _ px py]
  apply travelMoves_of_delta
  omega

theorem crossing_internal_heading (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow) (p q : CrossingPoint)
    (px : 0 < center.x) (py : 0 < center.y) (hx : center.x%3 = 0) (hy : center.y%3 = 0)
    (found : crossingFlow x center = some flow) (edge : advance flow p = some q) :
    let entry := portPosition center p
    let exit := portPosition center q
    routeHeading (x,entry,true) = some (directionFrom entry exit) ∧
      routeHeading (x,exit,false) = some (directionFrom entry exit) := by
  have inverted := (advance_retreat flow p q).mp edge
  have chartFrom := gridChart_port center p px py hx hy
  have chartTo := gridChart_port center q px py hx hy
  have vac (t : CrossingPoint) : ((portDelta t).1 == 0 && (portDelta t).2 == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro flag
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp flag
    exact delta_noncenter t ⟨beq_iff_eq.mp a,beq_iff_eq.mp b⟩
  constructor
  · simp [routeHeading,chartFrom,found,crossHeading,vac,crossingPort_delta,edge]
  · simp [routeHeading,chartTo,found,crossHeading,vac,crossingPort_delta,inverted]

end TFNP.PlanarPath
