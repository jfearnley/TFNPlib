import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-! # A stretched route reaches past the arm of its crossing chart -/

namespace TFNP.PlanarPath

private theorem segment_forward (a b p : Nat) (endAligned : b%3 = 0) (onCenter : p%3 = 0)
    (edge : segmentEdge a b p (p+1) = true) : segmentEdge a b (p+1) (p+2) = true := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge ⊢
  rcases edge with ⟨⟨lo,_⟩,hi⟩ | ⟨⟨_,wrong⟩,_⟩
  · exact Or.inl ⟨⟨by omega,True.intro⟩,by omega⟩
  · omega

private theorem segment_backward (a b p q : Nat) (endAligned : b%3 = 0) (onCenter : p%3 = 0)
    (moves : q+1 = p) (edge : segmentEdge a b p q = true) :
    0 < q ∧ segmentEdge a b q (q-1) = true := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge ⊢
  refine ⟨by omega,Or.inr ?_⟩
  omega

private theorem horizontal_positive (n i j : Nat) (p q : GridPoint)
    (step : p.x+1 = q.x) (aligned : p.x%3 = 0) (edge : rawRouteEdge n i j p q = true) :
    rawRouteEdge n i j q ⟨q.x+1,q.y⟩ = true := by
  have lane : verticalLane n i j % 3 = 0 := by unfold verticalLane; omega
  have pos := verticalLane_pos n i j
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge ⊢
  rcases edge with ((⟨⟨_,qy⟩,e⟩ | ⟨⟨px,qx⟩,_⟩) | ⟨⟨_,_⟩,e⟩) | ⟨⟨px,qx⟩,_⟩
  · have carry := segment_forward 0 (verticalLane n i j) p.x lane aligned (step.symm ▸ e)
    have cast : p.x+2 = q.x+1 := by omega
    exact Or.inl (Or.inl (Or.inl ⟨⟨qy,qy⟩,cast ▸ step ▸ carry⟩))
  · omega
  · simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    omega
  · omega

private theorem horizontal_negative (n i j : Nat) (p q : GridPoint)
    (step : q.x+1 = p.x) (aligned : p.x%3 = 0) (edge : rawRouteEdge n i j p q = true) :
    0 < q.x ∧ rawRouteEdge n i j q ⟨q.x-1,q.y⟩ = true := by
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge ⊢
  rcases edge with ((⟨⟨_,_⟩,e⟩ | ⟨⟨px,qx⟩,_⟩) | ⟨⟨_,qy⟩,e⟩) | ⟨⟨px,qx⟩,_⟩
  · simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    omega
  · omega
  · obtain ⟨positive,carry⟩ := segment_backward (verticalLane n i j) 0 p.x q.x (by decide) aligned step e
    exact ⟨positive,Or.inl (Or.inr ⟨⟨qy,qy⟩,carry⟩)⟩
  · omega

theorem rawRouteEdge_extends_east (n i j : Nat) (p : GridPoint) (aligned : p.x%3 = 0)
    (edge : rawRouteEdge n i j p ⟨p.x+1,p.y⟩ = true) :
    rawRouteEdge n i j ⟨p.x+1,p.y⟩ ⟨p.x+2,p.y⟩ = true :=
  horizontal_positive n i j p _ rfl aligned edge

theorem rawRouteEdge_extends_west (n i j : Nat) (p : GridPoint) (aligned : p.x%3 = 0)
    (pos : 0 < p.x) (edge : rawRouteEdge n i j p ⟨p.x-1,p.y⟩ = true) :
    1 < p.x ∧ rawRouteEdge n i j ⟨p.x-1,p.y⟩ ⟨p.x-2,p.y⟩ = true := by
  have step : p.x-1+1 = p.x := by omega
  obtain ⟨one,tail⟩ := horizontal_negative n i j p ⟨p.x-1,p.y⟩ step aligned edge
  have cast : p.x-1-1 = p.x-2 := by omega
  exact ⟨by omega,cast ▸ tail⟩

theorem rawRouteEdge_extends_north (n i j : Nat) (p : GridPoint) (aligned : p.y%3 = 0)
    (edge : rawRouteEdge n i j p ⟨p.x,p.y+1⟩ = true) :
    rawRouteEdge n i j ⟨p.x,p.y+1⟩ ⟨p.x,p.y+2⟩ = true := by
  have target : incomingRow j % 3 = 0 := by unfold incomingRow; omega
  have stem : outgoingRow j+3 = incomingRow j := by unfold outgoingRow incomingRow; omega
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge ⊢
  rcases edge with ((⟨⟨py,qy⟩,_⟩ | ⟨⟨px,_⟩,e⟩) | ⟨⟨py,qy⟩,_⟩) | ⟨⟨_,_⟩,e⟩
  · change p.y+1 = _ at qy
    omega
  · exact Or.inl (Or.inl (Or.inr ⟨⟨px,px⟩,segment_forward _ _ _ target aligned e⟩))
  · change p.y+1 = _ at qy
    omega
  · change segmentEdge (incomingRow j) (outgoingRow j) p.y (p.y+1) = true at e
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    omega

theorem rawRouteEdge_extends_south (n i j : Nat) (p : GridPoint) (aligned : p.y%3 = 0)
    (pos : 0 < p.y) (edge : rawRouteEdge n i j p ⟨p.x,p.y-1⟩ = true) :
    1 < p.y ∧ rawRouteEdge n i j ⟨p.x,p.y-1⟩ ⟨p.x,p.y-2⟩ = true := by
  have first : outgoingRow j % 3 = 0 := by unfold outgoingRow; omega
  have target : incomingRow j % 3 = 0 := by unfold incomingRow; omega
  have after : p.y-1+1 = p.y := by omega
  have cast : p.y-1-1 = p.y-2 := by omega
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge ⊢
  rcases edge with ((⟨⟨py,qy⟩,_⟩ | ⟨⟨px,_⟩,e⟩) | ⟨⟨py,qy⟩,_⟩) | ⟨⟨px,_⟩,e⟩
  · change p.y-1 = _ at qy
    omega
  · obtain ⟨positive,carry⟩ := segment_backward (outgoingRow i) (incomingRow j) p.y (p.y-1) target aligned after e
    exact ⟨by omega,Or.inl (Or.inl (Or.inr ⟨⟨px,px⟩,cast ▸ carry⟩))⟩
  · change p.y-1 = _ at qy
    omega
  · obtain ⟨positive,carry⟩ := segment_backward (incomingRow j) (outgoingRow j) p.y (p.y-1) first aligned after e
    exact ⟨by omega,Or.inr ⟨⟨px,px⟩,cast ▸ carry⟩⟩

end TFNP.PlanarPath
