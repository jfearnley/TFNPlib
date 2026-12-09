import TFNP.Reductions.EndOfLineToStrongSperner.CrossingArms

/-! # A straight step leaving a chart joins its arm to the opposite arm -/

namespace TFNP.PlanarPath

private theorem axisSeam (u : Nat) (different : 3*((u+1)/3) ≠ 3*((u+2)/3)) :
    (u : Int)-(3*((u+1)/3) : Nat) = 1 ∧
      (↑(u+1) : Int)-(3*((u+2)/3) : Nat) = -1 := by
  omega

private theorem east_seam (p q : GridPoint) (moves : Travel.east.move p = some q)
    (aligned : p.y%3 = 0) (different : (gridChart p).1 ≠ (gridChart q).1) :
    (gridChart p).2 = (1,0) ∧ (gridChart q).2 = (-1,0) := by
  change some ⟨p.x+1,p.y⟩ = some q at moves
  obtain rfl := (Option.some.inj moves).symm
  have diff : 3*((p.x+1)/3) ≠ 3*((p.x+2)/3) := by
    intro eq
    apply different
    change GridPoint.mk (3*((p.x+1)/3)) (3*((p.y+1)/3)) =
      GridPoint.mk (3*((p.x+2)/3)) (3*((p.y+1)/3))
    rw [eq]
  obtain ⟨a,b⟩ := axisSeam p.x diff
  have y : (p.y : Int) - (3*((p.y+1)/3) : Nat) = 0 := by omega
  change ((p.x : Int) - (3*((p.x+1)/3) : Nat), (p.y : Int) - (3*((p.y+1)/3) : Nat)) = (1,0) ∧
    ((↑(p.x+1) : Int) - (3*((p.x+2)/3) : Nat),(p.y : Int)-(3*((p.y+1)/3) : Nat)) = (-1,0)
  rw [a,b,y]
  exact ⟨rfl,rfl⟩

private theorem north_seam (p q : GridPoint) (moves : Travel.north.move p = some q)
    (aligned : p.x%3 = 0) (different : (gridChart p).1 ≠ (gridChart q).1) :
    (gridChart p).2 = (0,1) ∧ (gridChart q).2 = (0,-1) := by
  change some ⟨p.x,p.y+1⟩ = some q at moves
  obtain rfl := (Option.some.inj moves).symm
  have diff : 3*((p.y+1)/3) ≠ 3*((p.y+2)/3) := by
    intro eq
    apply different
    change GridPoint.mk (3*((p.x+1)/3)) (3*((p.y+1)/3)) =
      GridPoint.mk (3*((p.x+1)/3)) (3*((p.y+2)/3))
    rw [eq]
  obtain ⟨a,b⟩ := axisSeam p.y diff
  have x : (p.x : Int) - (3*((p.x+1)/3) : Nat) = 0 := by omega
  change ((p.x : Int) - (3*((p.x+1)/3) : Nat),(p.y : Int) - (3*((p.y+1)/3) : Nat)) = (0,1) ∧
    ((p.x : Int) - (3*((p.x+1)/3) : Nat),(↑(p.y+1) : Int)-(3*((p.y+2)/3) : Nat)) = (0,-1)
  rw [a,b,x]
  exact ⟨rfl,rfl⟩

theorem gridChart_step_seam (p q : GridPoint) (d : Travel) (moves : d.move p = some q)
    (aligned : (if d.isVertical then p.x else p.y)%3 = 0)
    (different : (gridChart p).1 ≠ (gridChart q).1) :
    (gridChart p).2 = (d.dx,d.dy) ∧ (gridChart q).2 = (d.flip.dx,d.flip.dy) := by
  cases d
  · exact east_seam p q moves aligned different
  · exact north_seam p q moves aligned different
  · have back := Travel.move_reverse .west p q moves
    have row := congrArg GridPoint.y (Option.some.inj back).symm
    change p.y = q.y at row
    change p.y%3 = 0 at aligned
    obtain ⟨entry,exit⟩ := east_seam q p back (row ▸ aligned) different.symm
    exact ⟨exit,entry⟩
  · have back := Travel.move_reverse .south p q moves
    have col := congrArg GridPoint.x (Option.some.inj back).symm
    change p.x = q.x at col
    change p.x%3 = 0 at aligned
    obtain ⟨entry,exit⟩ := north_seam q p back (col ▸ aligned) different.symm
    exact ⟨exit,entry⟩

theorem armStep_leaves_chart (center : GridPoint) (a : Arm) (q : GridPoint)
    (px : 0 < center.x) (py : 0 < center.y) (hx : center.x%3 = 0) (hy : center.y%3 = 0)
    (moves : a.outward.move (portPosition center (.arm a)) = some q) :
    (gridChart (portPosition center (.arm a))).1 ≠ (gridChart q).1 := by
  intro same
  rw [gridChart_port center (.arm a) px py hx hy] at same
  change center = (gridChart q).1 at same
  have before := portPosition_offset center (.arm a) px py
  have step := travelMoves_delta _ _ a.outward moves
  have after := gridChart_coordinates q
  have bounds := gridChart_offsets q
  change (-1 : Int) ≤ (gridChart q).2.1 ∧ (gridChart q).2.1 ≤ 1 ∧
    -1 ≤ (gridChart q).2.2 ∧ (gridChart q).2.2 ≤ 1 at bounds
  rw [← same] at after
  rcases a with ⟨ax,side⟩
  cases ax <;> cases side <;> simp only [portDelta,Arm.outward,Travel.dx,Travel.dy,↓reduceIte,
    Bool.false_eq_true] at before step <;> omega

end TFNP.PlanarPath
