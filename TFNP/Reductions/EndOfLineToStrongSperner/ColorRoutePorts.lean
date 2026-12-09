import TFNP.Reductions.EndOfLineToStrongSperner.RouteSteps

/-! # The source cable supplies the missing entrance at zero -/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)

def colorEntrance (x : EndOfLine.Instance) (p : GridPoint) : Option Travel :=
  if p.x == 0 && p.y == 0 then some .east else routeHeading (x,p,false)

theorem colorEntrance_eq (x : EndOfLine.Instance) (p : GridPoint) (other : p ≠ base 0) :
    colorEntrance x p = routeHeading (x,p,false) := by
  have h : ¬(p.x = 0 ∧ p.y = 0) := by
    rintro ⟨hx,hy⟩
    apply other
    rcases p with ⟨u,v⟩
    obtain rfl : u = 0 := hx
    obtain rfl : v = 0 := hy
    rfl
  simp only [colorEntrance,Bool.and_eq_true,beq_iff_eq,h,↓reduceIte]

theorem colorPorts_no_reverse (x : EndOfLine.Instance) (p : GridPoint) (incoming outgoing : Travel)
    (enters : colorEntrance x p = some incoming) (leaves : routeHeading (x,p,true) = some outgoing) :
    incoming.flip ≠ outgoing := by
  by_cases origin : p = base 0
  · subst p
    have heading : incoming = .east := (Option.some.inj enters).symm
    subst incoming
    intro back
    change Travel.west = outgoing at back
    subst outgoing
    exact routeHeading_left_out x 0 leaves
  · exact routeHeading_no_reverse x p incoming outgoing ((colorEntrance_eq x p origin).symm.trans enters) leaves

theorem sourceColor_leaves (x : EndOfLine.Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true) :
    routeHeading (x,base 0,true) = some .east := by
  have inside : 0 < vertexCount x := vertexCount_eq x ▸ Nat.two_pow_pos _
  have ready := (EndOfLine.readySource x valid inverse).1
  have arc : activeArc x 0 (vertexNext x 0) = true := by
    rw [activeArc_outgoing x valid 0 inside,bitsAt_zero]
    exact ready
  have allowed : unseparatedRoute (x,base 0,⟨1,0⟩) = true := (route_leaves_base x 0).trans arc
  have raw := rawOutgoing_port x (base 0) ⟨1,0⟩ .east rfl allowed
  have none : crossingFlow x (gridChart (base 0)).1 = none := crossingFlow_x_zero x 0
  exact (routeHeading_regular x (base 0) true none).trans
    (rawHeading_of_port x (base 0) .east true (crossingFlow_x_zero x 0) raw)

theorem colorEndpoint_recovers (x : EndOfLine.Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true)
    (p : GridPoint) (degree : (colorEntrance x p).isSome ≠ (routeHeading (x,p,true)).isSome) :
    p.x = 0 ∧ EndOfLine.IsSolution x (.vertex (bitsAt x (p.y/6))) := by
  have nonzero : p ≠ base 0 := by
    intro h
    subst p
    exact degree (by rw [sourceColor_leaves x valid inverse]; rfl)
  rw [colorEntrance_eq x p nonzero] at degree
  cases crossed : crossingFlow x (gridChart p).1 with
  | none =>
    rw [routeHeading_regular x p false crossed,routeHeading_regular x p true crossed] at degree
    refine rawEndpoint_recovers x valid p nonzero ?_
    intro same
    apply degree
    exact Bool.eq_iff_iff.mpr ((rawHeading_incoming x p).trans (same.trans (rawHeading_outgoing x p).symm))
  | some flow => exact (degree (crossingChart_balanced x p flow crossed)).elim

private theorem rawLine_no_entrance (x : EndOfLine.Instance) (valid : x.valid = true) :
    ¬ hasRawIncoming x (base 0) := by
  have checks := valid
  simp only [EndOfLine.Instance.valid,Bool.and_eq_true,beq_iff_eq] at checks
  have zeroInside : 0 < vertexCount x := vertexCount_eq x ▸ Nat.two_pow_pos _
  have stays : vertexPrev x 0 = 0 := by
    calc
      vertexPrev x 0 = Kuhn.readSlot (x.predecessor.eval (bitsAt x 0)) := rfl
      _ = Kuhn.readSlot (bitsAt x 0) := by rw [bitsAt_zero,checks.1.2]
      _ = 0 := read_bitsAt x 0 zeroInside
  rintro ⟨q,edge⟩
  obtain ⟨i,j,active,raw⟩ := unseparatedRoute_sound x q (base 0) edge
  have lane := verticalLane_pos (vertexCount x) i j
  simp only [rawRouteEdge,base,Nat.mul_zero,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at raw
  rcases raw with ((⟨⟨_,_⟩,line⟩ | ⟨⟨_,wrong⟩,_⟩) | ⟨⟨_,wrong⟩,_⟩) | ⟨⟨_,_⟩,stem⟩
  · change segmentEdge 0 (verticalLane (vertexCount x) i j) q.x 0 = true at line
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at line
    omega
  · change 0 = verticalLane (vertexCount x) i j at wrong
    omega
  · change 0 = incomingRow j at wrong
    unfold incomingRow at wrong
    omega
  · change segmentEdge (incomingRow j) (outgoingRow j) q.y 0 = true at stem
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at stem
    have jZero : j = 0 := by
      unfold outgoingRow incomingRow at stem
      omega
    subst j
    simp only [activeArc,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at active
    exact active.1.1.2 (active.2.symm.trans stays)

theorem sourceRoute_no_entrance (x : EndOfLine.Instance) (valid : x.valid = true) :
    routeHeading (x,base 0,false) = none := by
  have none : crossingFlow x (gridChart (base 0)).1 = none := crossingFlow_x_zero x 0
  rw [routeHeading_regular x (base 0) false none]
  cases eq : rawHeading x (base 0) false with
  | none => rfl
  | some d => exact (rawLine_no_entrance x valid ((rawHeading_incoming x (base 0)).mp (by rw [eq]; rfl))).elim

theorem colorPorts_link (x : EndOfLine.Instance) (valid : x.valid = true) (p q : GridPoint) (d : Travel)
    (moves : d.move p = some q) : routeHeading (x,p,true) = some d ↔ colorEntrance x q = some d := by
  constructor
  · intro chosen
    obtain ⟨next,step,arrives⟩ := routeHeading_step x p true d chosen
    change d.move p = some next at step
    have eq := Option.some.inj (step.symm.trans moves)
    subst next
    have other : q ≠ base 0 := by
      intro source
      subst q
      change routeHeading (x,base 0,false) = some d at arrives
      rw [sourceRoute_no_entrance x valid] at arrives
      contradiction
    exact (colorEntrance_eq x q other).trans arrives
  · intro chosen
    have other : q ≠ base 0 := by
      intro source
      subst q
      have expect : Travel.east = d := Option.some.inj chosen
      subst d
      have impossible : p.x+1 = 0 := congrArg GridPoint.x (Option.some.inj moves)
      omega
    have selected := (colorEntrance_eq x q other).symm.trans chosen
    obtain ⟨prior,step,leaves⟩ := routeHeading_step x q false d selected
    change d.flip.move q = some prior at step
    have eq := Option.some.inj (step.symm.trans (d.move_reverse p q moves))
    subst prior
    exact leaves

end TFNP.PlanarPath
