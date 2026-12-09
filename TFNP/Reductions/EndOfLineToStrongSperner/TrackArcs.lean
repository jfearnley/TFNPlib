import TFNP.Reductions.EndOfLineToStrongSperner.ActivePlanarRoute

/-! # Identify the routed arc that owns each straight track -/

namespace TFNP.PlanarPath

theorem horizontal_route_data (n i j : Nat) (p q : GridPoint)
    (edge : rawRouteEdge n i j p q = true) (step : p.x ≠ q.x) :
    p.y = q.y ∧
      ((p.y = outgoingRow i ∧ p.x+1 = q.x ∧ q.x ≤ verticalLane n i j) ∨
       (p.y = incomingRow j ∧ q.x+1 = p.x ∧ p.x ≤ verticalLane n i j)) := by
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨py,qy⟩,track⟩ | ⟨⟨px,qx⟩,_⟩) | ⟨⟨py,qy⟩,track⟩) | ⟨⟨px,qx⟩,_⟩
  · have side := verticalLane_pos n i j
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at track
    exact ⟨py.trans qy.symm,Or.inl ⟨py,by omega,by omega⟩⟩
  · exact (step (px.trans qx.symm)).elim
  · have side := verticalLane_pos n i j
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at track
    exact ⟨py.trans qy.symm,Or.inr ⟨py,by omega,by omega⟩⟩
  · exact (step (px.trans qx.symm)).elim

theorem vertical_route_data (n i j : Nat) (p q : GridPoint)
    (edge : rawRouteEdge n i j p q = true) (step : p.y ≠ q.y) :
    p.x = q.x ∧
      ((p.x = verticalLane n i j ∧ segmentEdge (outgoingRow i) (incomingRow j) p.y q.y = true) ∨
       (p.x = 0 ∧ q.y+1 = p.y ∧ outgoingRow j ≤ q.y ∧ p.y ≤ incomingRow j)) := by
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨py,qy⟩,_⟩ | ⟨⟨px,qx⟩,track⟩) | ⟨⟨py,qy⟩,_⟩) | ⟨⟨px,qx⟩,track⟩
  · exact (step (py.trans qy.symm)).elim
  · exact ⟨px.trans qx.symm,Or.inl ⟨px,track⟩⟩
  · exact (step (py.trans qy.symm)).elim
  · change segmentEdge (6*j+3) (6*j) p.y q.y = true at track
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at track
    have data : q.y+1 = p.y ∧ 6*j ≤ q.y ∧ p.y ≤ 6*j+3 := by
      rcases track with ⟨⟨_,_⟩,_⟩ | ⟨⟨lo,move⟩,hi⟩
      · omega
      · exact ⟨move,lo,hi⟩
    exact ⟨px.trans qx.symm,Or.inr ⟨px,data⟩⟩

theorem horizontal_track_owner (x : EndOfLine.Instance) (i j a b : Nat) (p q r s : GridPoint)
    (ij : activeArc x i j = true) (ab : activeArc x a b = true)
    (pq : rawRouteEdge (vertexCount x) i j p q = true) (rs : rawRouteEdge (vertexCount x) a b r s = true)
    (px : p.x ≠ q.x) (rx : r.x ≠ s.x) (row : p.y = r.y) : i = a ∧ j = b := by
  have left := (horizontal_route_data _ _ _ _ _ pq px).2
  have right := (horizontal_route_data _ _ _ _ _ rs rx).2
  simp only [activeArc,Bool.and_eq_true,beq_iff_eq] at ij ab
  rcases left with ⟨y,_,_⟩ | ⟨y,_,_⟩ <;> rcases right with ⟨z,_,_⟩ | ⟨z,_,_⟩
  · have same : i = a := by simp only [outgoingRow] at y z; omega
    exact ⟨same,ij.1.2.symm.trans ((congrArg (vertexNext x) same).trans ab.1.2)⟩
  · simp only [outgoingRow,incomingRow] at y z
    omega
  · simp only [outgoingRow,incomingRow] at y z
    omega
  · have same : j = b := by simp only [incomingRow] at y z; omega
    exact ⟨ij.2.symm.trans ((congrArg (vertexPrev x) same).trans ab.2),same⟩

theorem vertical_lane_owner (x : EndOfLine.Instance) (i j a b : Nat) (p q r s : GridPoint)
    (ij : activeArc x i j = true) (ab : activeArc x a b = true)
    (pq : rawRouteEdge (vertexCount x) i j p q = true) (rs : rawRouteEdge (vertexCount x) a b r s = true)
    (py : p.y ≠ q.y) (ry : r.y ≠ s.y) (column : p.x = r.x) (nonzero : p.x ≠ 0) : i = a ∧ j = b := by
  have left := (vertical_route_data _ _ _ _ _ pq py).2
  have right := (vertical_route_data _ _ _ _ _ rs ry).2
  simp only [activeArc,Bool.and_eq_true,decide_eq_true_eq] at ij ab
  rcases left with ⟨u,_⟩ | ⟨u,_⟩
  · rcases right with ⟨v,_⟩ | ⟨v,_⟩
    · exact verticalLane_injective ij.1.1.1.2 ab.1.1.1.2 (u.symm.trans (column.trans v))
    · exact (nonzero (column.trans v)).elim
  · exact (nonzero u).elim

end TFNP.PlanarPath
