import TFNP.Reductions.EndOfLineToStrongSperner.RouteHeadings

/-! # Raw route steps never run in both directions along one edge -/

namespace TFNP.PlanarPath

private theorem segment_asymmetric (a b p q : Nat) :
    segmentEdge a b p q = true → segmentEdge a b q p = true → False := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rintro (h | h) (g | g) <;> omega

private theorem routeArc_asymmetric (n i j : Nat) (p q : GridPoint)
    (go : rawRouteEdge n i j p q = true) (back : rawRouteEdge n i j q p = true) : False := by
  have rows := outgoingRow_ne_incomingRow i j
  have lane := verticalLane_pos n i j
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at go back
  rcases go with ((⟨⟨py,qy⟩,step⟩ | ⟨⟨px,qx⟩,step⟩) | ⟨⟨py,qy⟩,step⟩) | ⟨⟨px,qx⟩,step⟩ <;>
    rcases back with ((⟨⟨qy',py'⟩,step'⟩ | ⟨⟨qx',px'⟩,step'⟩) | ⟨⟨qy',py'⟩,step'⟩) | ⟨⟨qx',px'⟩,step'⟩
  all_goals try exact segment_asymmetric _ _ _ _ step step'
  all_goals
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at step step'
    rcases step with h | h <;> rcases step' with g | g <;> omega

theorem unseparatedRoute_asymmetric (x : EndOfLine.Instance) (p q : GridPoint)
    (go : unseparatedRoute (x,p,q) = true) : unseparatedRoute (x,q,p) = false := by
  apply Bool.eq_false_iff.mpr
  intro back
  by_cases row : p.y = q.y
  · by_cases outgoing : q.y%6 = 0
    · simp [unseparatedRoute,horizontalRoute,row,outgoing,Bool.and_eq_true] at go back
      exact routeArc_asymmetric _ _ _ _ _ go.2 back.2
    · by_cases incoming : q.y%6 = 3
      · simp [unseparatedRoute,horizontalRoute,row,incoming,Bool.and_eq_true] at go back
        exact routeArc_asymmetric _ _ _ _ _ go.2 back.2
      · simp [unseparatedRoute,horizontalRoute,row,outgoing,incoming] at go
  · have otherRow : q.y ≠ p.y := Ne.symm row
    by_cases col : p.x = q.x
    · by_cases stem : q.x = 0
      · simp [unseparatedRoute,verticalRoute,row,otherRow,col,stem,min_comm p.y q.y,Bool.and_eq_true] at go back
        exact routeArc_asymmetric _ _ _ _ _ go.2 back.2
      · simp [unseparatedRoute,verticalRoute,row,otherRow,col,stem,Bool.and_eq_true] at go back
        exact routeArc_asymmetric _ _ _ _ _ go.2 back.2
    · simp [unseparatedRoute,row,col] at go

theorem rawHeading_no_reverse (x : EndOfLine.Instance) (p : GridPoint) (incoming outgoing : Travel)
    (inward : rawHeading x p false = some incoming) (outward : rawHeading x p true = some outgoing) :
    incoming.flip ≠ outgoing := by
  intro reverse
  subst outgoing
  have entered := List.find?_some inward
  have exited := List.find?_some outward
  unfold rawToward at entered exited
  simp only [Bool.false_eq_true,↓reduceIte] at entered exited
  cases step : incoming.flip.move p with
  | none => simp [step] at entered
  | some q =>
    simp only [step] at entered exited
    have falseEdge := unseparatedRoute_asymmetric x p q exited
    rw [entered] at falseEdge
    contradiction

end TFNP.PlanarPath
