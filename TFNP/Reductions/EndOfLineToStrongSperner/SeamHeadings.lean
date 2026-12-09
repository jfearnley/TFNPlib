import TFNP.Reductions.EndOfLineToStrongSperner.ChartSeams

/-! # Neighboring charts agree on the heading at a crossing seam -/

namespace TFNP.PlanarPath

theorem not_crossing_of_chart (x : EndOfLine.Instance) (p : GridPoint)
    (absent : crossingFlow x (gridChart p).1 = none) : crossingFlow x p = none := by
  cases h : crossingFlow x p with
  | none => rfl
  | some flow =>
    obtain ⟨hx,hy⟩ := crossingFlow_aligned x p flow h
    rw [gridChart_center p hx hy] at absent
    change crossingFlow x p = none at absent
    rw [h] at absent
    contradiction

theorem routeHeading_regular (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool)
    (absent : crossingFlow x (gridChart p).1 = none) : routeHeading (x,p,outgoing) = rawHeading x p outgoing := by
  cases chart : gridChart p with
  | mk c offset =>
    rw [chart] at absent
    simp only [routeHeading,chart,absent]

theorem chart_port_position (p : GridPoint) (port : CrossingPoint)
    (px : 0 < (gridChart p).1.x) (py : 0 < (gridChart p).1.y)
    (offsets : (gridChart p).2 = portDelta port) : p = portPosition (gridChart p).1 port := by
  have pCoord := gridChart_coordinates p
  have qCoord := portPosition_offset (gridChart p).1 port px py
  change _ + ((gridChart p).2).1 = (p.x : Int) ∧ _ + ((gridChart p).2).2 = (p.y : Int) at pCoord
  rw [offsets] at pCoord
  generalize portPosition (gridChart p).1 port = q at qCoord ⊢
  have eqX : p.x = q.x := by omega
  have eqY : p.y = q.y := by omega
  cases p
  cases q
  exact (GridPoint.mk.injEq ..).mpr ⟨eqX,eqY⟩

theorem routeHeading_of_external_raw (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel) (outgoing : Bool)
    (moves : (if outgoing then d else d.flip).move p = some q)
    (different : (gridChart p).1 ≠ (gridChart q).1)
    (port : rawToward x p d outgoing = true) : routeHeading (x,p,outgoing) = some d := by
  let movement := if outgoing then d else d.flip
  have movesAlong : movement.isVertical = d.isVertical := by cases outgoing <;> cases d <;> rfl
  have aligned : (if movement.isVertical then p.x else p.y)%3 = 0 := by
    rw [movesAlong]
    cases outgoing
    · exact rawIncoming_aligned x p d port
    · exact rawOutgoing_aligned x p d port
  let center := (gridChart p).1
  have sameDirection : (if outgoing then movement else movement.flip) = d := by
    cases outgoing <;> cases d <;> rfl
  cases flowAt : crossingFlow x center with
  | none =>
    have picked := rawHeading_of_port x p d outgoing (not_crossing_of_chart x p flowAt) port
    exact (routeHeading_regular x p outgoing flowAt).trans picked
  | some flow =>
    obtain ⟨px,py⟩ := crossing_has_room x center flow flowAt
    have offsets := (gridChart_step_seam p q movement moves aligned different).1
    have onPort : p = portPosition center (.arm movement.arm) :=
      chart_port_position p (.arm movement.arm) px py (offsets.trans (Travel.arm_delta movement).symm)
    have expected : (if outgoing then movement.arm.outward else movement.arm.outward.flip) = d := by
      simpa only [Travel.arm_outward] using sameDirection
    have port' : rawToward x (portPosition center (.arm movement.arm))
        (if outgoing then movement.arm.outward else movement.arm.outward.flip) outgoing = true := by
      rw [← onPort,expected]
      exact port
    have flag := crossingArm_external_flag x center flow movement.arm flowAt outgoing port'
    have heading := crossingArm_external_heading x center flow movement.arm flowAt
    change routeHeading (x,portPosition center (.arm movement.arm),flow.isExit movement.arm) =
      some (movement.arm.heading flow) at heading
    rw [← flag,Arm.heading,← flag,expected] at heading
    change routeHeading (x,p,outgoing) = some d
    rw [onPort]
    exact heading

theorem routeHeading_seam (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel)
    (moves : d.move p = some q) (different : (gridChart p).1 ≠ (gridChart q).1)
    (raw : rawToward x p d true = true) :
    routeHeading (x,p,true) = some d ∧ routeHeading (x,q,false) = some d := by
  have there : rawToward x q d false = true := (rawToward_connected x p q d moves).symm.trans raw
  exact ⟨routeHeading_of_external_raw x p q d true moves different raw,
    routeHeading_of_external_raw x q p d false (d.move_reverse p q moves) different.symm there⟩

end TFNP.PlanarPath
