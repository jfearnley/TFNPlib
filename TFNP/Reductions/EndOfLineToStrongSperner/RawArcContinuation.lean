import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-! # Internal vertices of a routed source arc have both directions -/

namespace TFNP.PlanarPath

private theorem point_eq {p q : GridPoint} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  exact GridPoint.mk.injEq .. |>.mpr ⟨hx,hy⟩

private theorem segment_interior_left (a b p q : Nat) (edge : segmentEdge a b p q = true) :
    (a < q ∧ q ≤ b ∧ p+1 = q) ∨ (b ≤ q ∧ q < a ∧ q+1 = p) := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge
  rcases edge with ⟨⟨_,_⟩,_⟩ | ⟨⟨_,_⟩,_⟩ <;> omega

private theorem segment_interior_right (a b p q : Nat) (edge : segmentEdge a b p q = true) :
    (a ≤ p ∧ p < b ∧ p+1 = q) ∨ (b < p ∧ p ≤ a ∧ q+1 = p) := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge
  rcases edge with ⟨⟨_,_⟩,_⟩ | ⟨⟨_,_⟩,_⟩ <;> omega

private theorem route_outgoing (n i j : Nat) (p q : GridPoint) (hp : p.y = outgoingRow i)
    (hq : q.y = outgoingRow i) (edge : segmentEdge 0 (verticalLane n i j) p.x q.x = true) :
    rawRouteEdge n i j p q = true := by simp [rawRouteEdge,hp,hq,edge]

private theorem route_lane (n i j : Nat) (p q : GridPoint) (hp : p.x = verticalLane n i j)
    (hq : q.x = verticalLane n i j) (edge : segmentEdge (outgoingRow i) (incomingRow j) p.y q.y = true) :
    rawRouteEdge n i j p q = true := by simp [rawRouteEdge,hp,hq,edge]

private theorem route_incoming (n i j : Nat) (p q : GridPoint) (hp : p.y = incomingRow j)
    (hq : q.y = incomingRow j) (edge : segmentEdge (verticalLane n i j) 0 p.x q.x = true) :
    rawRouteEdge n i j p q = true := by simp [rawRouteEdge,hp,hq,edge]

private theorem route_stem (n i j : Nat) (p q : GridPoint) (hp : p.x = 0) (hq : q.x = 0)
    (edge : segmentEdge (incomingRow j) (outgoingRow j) p.y q.y = true) :
    rawRouteEdge n i j p q = true := by simp [rawRouteEdge,hp,hq,edge]

private theorem positiveSegment {a b p : Nat} (lo : a ≤ p) (hi : p < b) : segmentEdge a b p (p+1) = true := by
  simp [segmentEdge,lo,Nat.succ_le_of_lt hi]

private theorem negativeSegment {a b p : Nat} (lo : b < p) (hi : p ≤ a) : segmentEdge a b p (p-1) = true := by
  have low : b ≤ p-1 := by omega
  have exactStep : p-1+1 = p := by omega
  simp [segmentEdge,low,hi,exactStep]

theorem rawRouteEdge_continues {n i j : Nat} {p q : GridPoint} (edge : rawRouteEdge n i j p q = true)
    (notTarget : q ≠ base j) : ∃ r, rawRouteEdge n i j q r = true := by
  let a := outgoingRow i
  let b := incomingRow j
  let c := verticalLane n i j
  have disjoint : a ≠ b := outgoingRow_ne_incomingRow i j
  have cPos : 0 < c := verticalLane_pos n i j
  have stemLength : incomingRow j = outgoingRow j+3 := by unfold incomingRow outgoingRow; omega
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨_,hq⟩,out⟩ | ⟨⟨_,hq⟩,lane⟩) | ⟨⟨_,hq⟩,incoming⟩) | ⟨⟨_,hq⟩,stem⟩
  · have h := segment_interior_left 0 c p.x q.x out
    have qBound : q.x ≤ c := by omega
    by_cases hi : q.x < c
    · exact ⟨⟨q.x+1,a⟩,route_outgoing _ _ _ _ _ hq rfl (positiveSegment (Nat.zero_le _) hi)⟩
    · have atLane : q.x = c := by omega
      rcases lt_or_gt_of_ne disjoint with rising | falling
      · refine ⟨⟨c,q.y+1⟩,route_lane _ _ _ _ _ atLane rfl (positiveSegment (le_of_eq ?_) ?_)⟩
        · exact hq.symm
        · exact hq.symm ▸ rising
      · refine ⟨⟨c,q.y-1⟩,route_lane _ _ _ _ _ atLane rfl (negativeSegment ?_ (le_of_eq hq))⟩
        exact hq.symm ▸ falling
  · have h := segment_interior_left a b p.y q.y lane
    by_cases last : q.y = b
    · exact ⟨⟨q.x-1,b⟩,route_incoming _ _ _ _ _ last rfl
        (negativeSegment (hq.symm ▸ cPos) (le_of_eq hq))⟩
    · rcases h with fwd | rev
      · exact ⟨⟨c,q.y+1⟩,route_lane _ _ _ _ _ hq rfl (positiveSegment (by omega) (by omega))⟩
      · exact ⟨⟨c,q.y-1⟩,route_lane _ _ _ _ _ hq rfl (negativeSegment (by omega) (by omega))⟩
  · have h := segment_interior_left c 0 p.x q.x incoming
    by_cases atStem : q.x = 0
    · exact ⟨⟨0,q.y-1⟩,route_stem _ _ _ _ _ atStem rfl (negativeSegment (by omega) (le_of_eq hq))⟩
    · refine ⟨⟨q.x-1,b⟩,route_incoming _ _ _ _ _ hq rfl (negativeSegment (Nat.pos_of_ne_zero atStem) ?_)⟩
      omega
  · have h := segment_interior_left (incomingRow j) (outgoingRow j) p.y q.y stem
    have notEnd : q.y ≠ outgoingRow j := by
      intro final
      apply notTarget
      exact point_eq hq final
    exact ⟨⟨0,q.y-1⟩,route_stem _ _ _ _ _ hq rfl (negativeSegment (by omega) (by omega))⟩

theorem rawRouteEdge_precedes {n i j : Nat} {p q : GridPoint} (edge : rawRouteEdge n i j p q = true)
    (notSource : p ≠ base i) : ∃ r, rawRouteEdge n i j r p = true := by
  let a := outgoingRow i
  let b := incomingRow j
  let c := verticalLane n i j
  have disjoint : a ≠ b := outgoingRow_ne_incomingRow i j
  have cPos : 0 < c := verticalLane_pos n i j
  have stemLength : incomingRow j = outgoingRow j+3 := by unfold incomingRow outgoingRow; omega
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨hp,_⟩,out⟩ | ⟨⟨hp,_⟩,lane⟩) | ⟨⟨hp,_⟩,incoming⟩) | ⟨⟨hp,_⟩,stem⟩
  · have h := segment_interior_right 0 c p.x q.x out
    have isPos : 0 < p.x := by
      apply Nat.pos_of_ne_zero
      intro zero
      apply notSource
      exact point_eq zero hp
    have after : p.x-1+1 = p.x := by omega
    refine ⟨⟨p.x-1,a⟩,route_outgoing _ _ _ _ _ rfl hp ?_⟩
    simpa only [after] using (positiveSegment (b := c) (p := p.x-1) (Nat.zero_le _) (by omega))
  · have h := segment_interior_right a b p.y q.y lane
    by_cases first : p.y = a
    · refine ⟨⟨p.x-1,a⟩,route_outgoing _ _ _ _ _ rfl first ?_⟩
      have after : p.x-1+1 = p.x := by omega
      simpa only [after] using (positiveSegment (b := c) (p := p.x-1) (Nat.zero_le _) (by omega))
    · rcases h with fwd | rev
      · refine ⟨⟨c,p.y-1⟩,route_lane _ _ _ _ _ rfl hp ?_⟩
        have after : p.y-1+1 = p.y := by omega
        simpa only [after] using (positiveSegment (a := a) (b := b) (p := p.y-1) (by omega) (by omega))
      · refine ⟨⟨c,p.y+1⟩,route_lane _ _ _ _ _ rfl hp ?_⟩
        simpa only [Nat.add_sub_cancel] using (negativeSegment (a := a) (b := b) (p := p.y+1) (by omega) (by omega))
  · have h := segment_interior_right c 0 p.x q.x incoming
    by_cases first : p.x = c
    · rcases lt_or_gt_of_ne disjoint with rising | falling
      · refine ⟨⟨c,p.y-1⟩,route_lane _ _ _ _ _ rfl first ?_⟩
        have after : p.y-1+1 = p.y := by omega
        simpa only [after] using (positiveSegment (a := a) (b := b) (p := p.y-1) (by omega) (by omega))
      · refine ⟨⟨c,p.y+1⟩,route_lane _ _ _ _ _ rfl first ?_⟩
        simpa only [Nat.add_sub_cancel] using (negativeSegment (a := a) (b := b) (p := p.y+1) (by omega) (by omega))
    · refine ⟨⟨p.x+1,b⟩,route_incoming _ _ _ _ _ rfl hp ?_⟩
      simpa only [Nat.add_sub_cancel] using (negativeSegment (a := c) (b := 0) (p := p.x+1) (by omega) (by omega))
  · have h := segment_interior_right (incomingRow j) (outgoingRow j) p.y q.y stem
    by_cases first : p.y = b
    · refine ⟨⟨1,b⟩,route_incoming _ _ _ _ _ rfl first ?_⟩
      rw [hp]
      exact negativeSegment (show 0 < (1 : Nat) by decide) cPos
    · refine ⟨⟨0,p.y+1⟩,route_stem _ _ _ _ _ rfl hp ?_⟩
      simpa only [Nat.add_sub_cancel] using (negativeSegment (a := incomingRow j) (b := outgoingRow j)
        (p := p.y+1) (by omega) (by omega))

end TFNP.PlanarPath
