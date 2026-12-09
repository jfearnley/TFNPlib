import TFNP.Reductions.EndOfLineToStrongSperner.CrossingDegree

/-! # Tabulate the local geometry of both crossing turns -/

namespace TFNP.PlanarPath

def portHeading (flow : Flow) (port : CrossingPoint) (outgoing : Bool) : Option Travel :=
  match (if outgoing then advance flow port else retreat flow port) with
  | some next => some (if outgoing then offsetHeading port next else offsetHeading next port)
  | none =>
    match port with
    | .arm a => some (a.heading flow)
    | .corner .. => none

theorem crossing_port_heading (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow)
    (port : CrossingPoint) (outgoing : Bool) (found : crossingFlow x center = some flow) :
    routeHeading (x,portPosition center port,outgoing) = portHeading flow port outgoing := by
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x center flow found
  have chart := gridChart_port center port px py hx hy
  have offset := crossingPort_delta port
  have outsideCenter : ((portDelta port).1 == 0 && (portDelta port).2 == 0) = false := by
    rcases port with ⟨⟨a,b⟩⟩ | ⟨a,b⟩ <;> cases a <;> cases b <;> decide
  cases outgoing
  · cases prev : retreat flow port with
    | some prior =>
      have step := (advance_retreat flow prior port).mpr prev
      have links := crossing_internal_heading x center flow prior port px py hx hy found step
      simpa only [portHeading,Bool.false_eq_true,↓reduceIte,prev,portDirection_offset _ _ _ px py] using links.2
    | none =>
      cases port with
      | arm a =>
        have external : flow.isExit a = false := by
          cases e : flow.isExit a
          · rfl
          · simp [retreat,e] at prev
        have chosen := crossingArm_external_heading x center flow a found
        simpa only [external,portHeading,Bool.false_eq_true,↓reduceIte,prev] using chosen
      | corner a b => simp [routeHeading,chart,found,crossHeading,outsideCenter,offset,prev,portHeading]
  · cases next : advance flow port with
    | some target =>
      have links := crossing_internal_heading x center flow port target px py hx hy found next
      simpa only [portHeading,↓reduceIte,next,portDirection_offset _ _ _ px py] using links.1
    | none =>
      cases port with
      | arm a =>
        have external : flow.isExit a = true := by
          cases e : flow.isExit a
          · simp [advance,e] at next
          · rfl
        have chosen := crossingArm_external_heading x center flow a found
        simpa only [external,portHeading,↓reduceIte,next] using chosen
      | corner a b => simp [routeHeading,chart,found,crossHeading,outsideCenter,offset,next,portHeading]

theorem portHeading_no_reverse (flow : Flow) (port : CrossingPoint) (incoming outgoing : Travel)
    (enters : portHeading flow port false = some incoming) (leaves : portHeading flow port true = some outgoing) :
    incoming.flip ≠ outgoing := by
  rcases flow with ⟨h,v⟩
  rcases port with ⟨⟨a,b⟩⟩ | ⟨a,b⟩ <;> cases h <;> cases v <;> cases a <;> cases b <;>
    simp [portHeading,offsetHeading,advance,retreat,armCorner,cornerArms,Arm.heading,Arm.outward,
      Flow.isExit,portDelta,Travel.flip] at enters leaves ⊢
  all_goals (subst incoming; subst outgoing; decide)

theorem crossingChart_position (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (found : crossingFlow x (gridChart p).1 = some flow) :
    ((gridChart p).2 = (0,0)) ∨ ∃ port, p = portPosition (gridChart p).1 port := by
  by_cases atCenter : (gridChart p).2 = (0,0)
  · exact Or.inl atCenter
  · obtain ⟨px,py⟩ := crossing_has_room x (gridChart p).1 flow found
    have offsets := gridChart_offsets p
    let u := (gridChart p).2.1
    let v := (gridChart p).2.2
    change (-1 : Int) ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 at offsets
    have outside : ¬(u = 0 ∧ v = 0) := by
      rintro ⟨h,k⟩
      apply atCenter
      exact Prod.ext h k
    let port := crossingPort u v
    have reconstructed := crossingPort_offsets u v ⟨offsets.1,offsets.2.1⟩ offsets.2.2 outside
    exact Or.inr ⟨port,chart_port_position p port px py reconstructed.symm⟩

theorem routeHeading_at_crossing_center (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow) (outgoing : Bool)
    (found : crossingFlow x (gridChart p).1 = some flow) (atCenter : (gridChart p).2 = (0,0)) :
    routeHeading (x,p,outgoing) = none := by
  let center := (gridChart p).1
  have chart : gridChart p = (center,0,0) := by
    change (center,(gridChart p).2) = _
    rw [atCenter]
  change crossingFlow x center = some flow at found
  simp [routeHeading,chart,found,crossHeading]

theorem routeHeading_no_reverse (x : EndOfLine.Instance) (p : GridPoint) (incoming outgoing : Travel)
    (enters : routeHeading (x,p,false) = some incoming) (leaves : routeHeading (x,p,true) = some outgoing) :
    incoming.flip ≠ outgoing := by
  cases found : crossingFlow x (gridChart p).1 with
  | none =>
    rw [routeHeading_regular x p false found] at enters
    rw [routeHeading_regular x p true found] at leaves
    exact rawHeading_no_reverse x p incoming outgoing enters leaves
  | some flow =>
    rcases crossingChart_position x p flow found with atCenter | ⟨port,onPort⟩
    · rw [routeHeading_at_crossing_center x p flow false found atCenter] at enters
      contradiction
    · have inbound := crossing_port_heading x (gridChart p).1 flow port false found
      have outbound := crossing_port_heading x (gridChart p).1 flow port true found
      rw [← onPort] at inbound outbound
      exact portHeading_no_reverse flow port incoming outgoing (inbound.symm.trans enters) (outbound.symm.trans leaves)

end TFNP.PlanarPath
