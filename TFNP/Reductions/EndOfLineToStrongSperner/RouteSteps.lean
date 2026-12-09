import TFNP.Reductions.EndOfLineToStrongSperner.CrossingLocalHeadings

/-! # Every selected heading connects to the corresponding port of its neighbor -/

namespace TFNP.PlanarPath

private theorem reverseRawPort (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel) (outgoing : Bool)
    (moves : (if outgoing then d else d.flip).move p = some q)
    (port : rawToward x p d outgoing = true) :
    (if !outgoing then d else d.flip).move q = some p ∧ rawToward x q d (!outgoing) = true := by
  cases outgoing
  · have backward := Travel.move_reverse d.flip p q moves
    have forward : d.move q = some p := by cases d <;> exact backward
    exact ⟨forward,(rawToward_connected x q p d forward).trans port⟩
  · exact ⟨Travel.move_reverse d p q moves,(rawToward_connected x p q d moves).symm.trans port⟩

private theorem regularRoute_step (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool)
    (regular : crossingFlow x (gridChart p).1 = none) (selected : routeHeading (x,p,outgoing) = some d) :
    ∃ q, (if outgoing then d else d.flip).move p = some q ∧ routeHeading (x,q,!outgoing) = some d := by
  rw [routeHeading_regular x p outgoing regular] at selected
  have named := List.find?_some selected
  obtain ⟨q,moves,_⟩ := rawToward_selects x p d outgoing named
  obtain ⟨back,toward⟩ := reverseRawPort x p q d outgoing moves named
  refine ⟨q,moves,?_⟩
  by_cases charts : (gridChart p).1 = (gridChart q).1
  · have absent : crossingFlow x (gridChart q).1 = none := charts ▸ regular
    rw [routeHeading_regular x q (!outgoing) absent]
    exact rawHeading_of_port x q d (!outgoing) (not_crossing_of_chart x q absent) toward
  · exact routeHeading_of_external_raw x q p d (!outgoing) back (Ne.symm charts) toward

private theorem crossingArmRoute_step (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x center = some flow) :
    let p := portPosition center (.arm a)
    ∃ q, a.outward.move p = some q ∧ routeHeading (x,q,!(flow.isExit a)) = some (a.heading flow) := by
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x center flow found
  let p := portPosition center (.arm a)
  obtain ⟨q,moves,edge⟩ := crossingArm_step x center flow a found
  have step : (if flow.isExit a then a.heading flow else (a.heading flow).flip) = a.outward := by
    unfold Arm.heading
    cases flow.isExit a <;> cases a.outward <;> rfl
  have along : (if flow.isExit a then a.heading flow else (a.heading flow).flip).move p = some q := by
    rw [step]
    exact moves
  obtain ⟨back,toward⟩ := reverseRawPort x p q (a.heading flow) (flow.isExit a) along edge
  have other := (armStep_leaves_chart center a q px py hx hy moves).symm
  exact ⟨q,moves,routeHeading_of_external_raw x q p (a.heading flow) (!flow.isExit a) back other toward⟩

private theorem crossingPortRoute_step (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow) (port : CrossingPoint)
    (outgoing : Bool) (d : Travel) (found : crossingFlow x center = some flow)
    (selected : routeHeading (x,portPosition center port,outgoing) = some d) :
    ∃ q, (if outgoing then d else d.flip).move (portPosition center port) = some q ∧
      routeHeading (x,q,!outgoing) = some d := by
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x center flow found
  cases outgoing
  · cases prev : retreat flow port with
    | some target =>
      have advance := (advance_retreat flow target port).mpr prev
      have steps := crossing_internal_heading x center flow target port px py hx hy found advance
      have direction := Option.some.inj (steps.2.symm.trans selected)
      have moves := portStep_moves center flow target port px py advance
      dsimp only at steps moves
      rw [direction] at moves steps
      exact ⟨portPosition center target,Travel.move_reverse _ _ _ moves,steps.1⟩
    | none =>
      rw [crossing_port_heading x center flow port false found] at selected
      cases port with
      | corner a b => simp [portHeading,prev] at selected
      | arm a =>
        have flag : flow.isExit a = false := by
          cases e : flow.isExit a
          · rfl
          · simp [retreat,e] at prev
        have eq : a.heading flow = d := by simpa [portHeading,prev] using selected
        obtain ⟨q,moves,link⟩ := crossingArmRoute_step x center flow a found
        rw [Arm.heading,flag] at eq
        rw [flag] at link
        change a.outward.flip = d at eq
        have opposite : d.flip = a.outward := by rw [← eq]; cases a.outward <;> rfl
        exact ⟨q,by simpa only [Bool.false_eq_true,↓reduceIte,opposite] using moves,by simpa [Arm.heading,flag,eq] using link⟩
  · cases next : advance flow port with
    | some target =>
      have steps := crossing_internal_heading x center flow port target px py hx hy found next
      have direction := Option.some.inj (steps.1.symm.trans selected)
      have moves := portStep_moves center flow port target px py next
      dsimp only at steps moves
      rw [direction] at moves steps
      exact ⟨portPosition center target,moves,steps.2⟩
    | none =>
      rw [crossing_port_heading x center flow port true found] at selected
      cases port with
      | corner a b => simp [portHeading,next] at selected
      | arm a =>
        have flag : flow.isExit a = true := by
          cases e : flow.isExit a
          · simp [advance,e] at next
          · rfl
        have eq : a.heading flow = d := by simpa [portHeading,next] using selected
        obtain ⟨q,moves,link⟩ := crossingArmRoute_step x center flow a found
        rw [flag,eq] at link
        rw [Arm.heading,flag] at eq
        change a.outward = d at eq
        rw [eq] at moves
        exact ⟨q,moves,link⟩

theorem routeHeading_step (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool) (d : Travel)
    (chosen : routeHeading (x,p,outgoing) = some d) :
    ∃ q, (if outgoing then d else d.flip).move p = some q ∧ routeHeading (x,q,!outgoing) = some d := by
  cases found : crossingFlow x (gridChart p).1 with
  | none => exact regularRoute_step x p d outgoing found chosen
  | some flow =>
    rcases crossingChart_position x p flow found with atCenter | ⟨port,onPort⟩
    · rw [routeHeading_at_crossing_center x p flow outgoing found atCenter] at chosen
      contradiction
    · let center := (gridChart p).1
      have atPort : routeHeading (x,portPosition center port,outgoing) = some d := by
        have eq : portPosition center port = p := onPort.symm
        rw [eq]
        exact chosen
      obtain ⟨q,moves,link⟩ := crossingPortRoute_step x center flow port outgoing d found atPort
      exact ⟨q,by rwa [onPort],link⟩

end TFNP.PlanarPath
