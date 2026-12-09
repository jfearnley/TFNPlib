import TFNP.Reductions.EndOfLineToStrongSperner.ArcFunctionality
import TFNP.Reductions.EndOfLineToStrongSperner.ParallelPorts

/-! # Two simultaneous departures or arrivals occur only at a replaced crossing -/

namespace TFNP.PlanarPath

theorem mixedTracks_crossing (x : EndOfLine.Instance) (p q r : GridPoint) (outgoing : Bool)
    (horizontal : p.x ≠ q.x) (vertical : p.y ≠ r.y)
    (hEdge : (if outgoing then unseparatedRoute (x,p,q) else unseparatedRoute (x,q,p)) = true)
    (vEdge : (if outgoing then unseparatedRoute (x,p,r) else unseparatedRoute (x,r,p)) = true) :
    (crossingFlow x p).isSome = true := by
  let hTail := if outgoing then p else q
  let hHead := if outgoing then q else p
  let vTail := if outgoing then p else r
  let vHead := if outgoing then r else p
  have hOn : unseparatedRoute (x,hTail,hHead) = true := by cases outgoing <;> exact hEdge
  have vOn : unseparatedRoute (x,vTail,vHead) = true := by cases outgoing <;> exact vEdge
  have hMove : hTail.x ≠ hHead.x := by cases outgoing <;> first | exact horizontal | exact horizontal.symm
  have vMove : vTail.y ≠ vHead.y := by cases outgoing <;> first | exact vertical | exact vertical.symm
  obtain ⟨i,j,hArc,hRaw⟩ := unseparatedRoute_sound x hTail hHead hOn
  obtain ⟨a,b,vArc,vRaw⟩ := unseparatedRoute_sound x vTail vHead vOn
  have hSpan := horizontal_route_data _ _ _ _ _ hRaw hMove
  have vSpan := vertical_route_data _ _ _ _ _ vRaw vMove
  have sameCol : p.x = r.x := by cases outgoing <;> first | exact vSpan.1 | exact vSpan.1.symm
  have sameRow : p.y = q.y := by cases outgoing <;> first | exact hSpan.1 | exact hSpan.1.symm
  have differ : q ≠ r := by
    intro eq
    apply horizontal
    exact sameCol.trans (congrArg GridPoint.x eq).symm
  have differentArcs (owners : i = a ∧ j = b) : False := by
    obtain ⟨rfl,rfl⟩ := owners
    apply differ
    cases outgoing
    · exact rawRouteEdge_in_unique hRaw vRaw
    · exact rawRouteEdge_out_unique hRaw vRaw
  have hOwners := hArc
  have vOwners := vArc
  simp only [activeArc,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hOwners vOwners
  have columnPos : 0 < p.x := by
    by_contra! atZero
    have px : p.x = 0 := by omega
    rcases vSpan.2 with ⟨lane,_⟩ | ⟨_,step,lo,hi⟩
    · have nonzero : 0 < verticalLane (vertexCount x) a b := verticalLane_pos ..
      cases outgoing <;> simp only [vTail,Bool.false_eq_true,↓reduceIte] at lane <;> omega
    · rcases hSpan.2 with ⟨row,stepH,_⟩ | ⟨row,stepH,_⟩ <;> cases outgoing
      all_goals
        simp only [hTail,hHead,vTail,vHead,Bool.false_eq_true,↓reduceIte,
          outgoingRow,incomingRow] at row stepH step lo hi
        omega
  obtain ⟨lane,verticalStep⟩ : p.x = verticalLane (vertexCount x) a b ∧
      segmentEdge (outgoingRow a) (incomingRow b) vTail.y vHead.y = true := by
    rcases vSpan.2 with ⟨col,step⟩ | ⟨zero,_⟩
    · refine ⟨?_,step⟩
      cases outgoing
      · exact sameCol.trans col
      · exact col
    · exfalso
      cases outgoing
      · exact columnPos.ne' (sameCol.trans zero)
      · exact columnPos.ne' zero
  have beforeBend : p.x < verticalLane (vertexCount x) i j := by
    have fits : p.x ≤ verticalLane (vertexCount x) i j := by
      rcases hSpan.2 with ⟨_,step,bound⟩ | ⟨_,step,bound⟩ <;> cases outgoing
      all_goals
        simp only [hTail,hHead,Bool.false_eq_true,↓reduceIte] at step bound
        omega
    apply lt_of_le_of_ne fits
    intro atBend
    exact differentArcs (verticalLane_injective hOwners.1.1.1.2 vOwners.1.1.1.2 (atBend.symm.trans lane))
  have rowKind : p.y = outgoingRow i ∨ p.y = incomingRow j := by
    rcases hSpan.2 with ⟨row,_,_⟩ | ⟨row,_,_⟩
    · exact Or.inl (by cases outgoing <;> first | exact sameRow.trans row | exact row)
    · exact Or.inr (by cases outgoing <;> first | exact sameRow.trans row | exact row)
  have noStart : p.y ≠ outgoingRow a := by
    intro y
    rcases rowKind with outgoingOverlap | incomingOverlap
    · have eq : i = a := by simp only [outgoingRow] at y outgoingOverlap; omega
      exact differentArcs ⟨eq,hOwners.1.2.symm.trans ((congrArg (vertexNext x) eq).trans vOwners.1.2)⟩
    · simp only [incomingRow,outgoingRow] at y incomingOverlap
      omega
  have noEnd : p.y ≠ incomingRow b := by
    intro y
    rcases rowKind with outgoingOverlap | incomingOverlap
    · simp only [incomingRow,outgoingRow] at y outgoingOverlap
      omega
    · have eq : j = b := by simp only [incomingRow] at y incomingOverlap; omega
      exact differentArcs ⟨hOwners.2.symm.trans ((congrArg (vertexPrev x) eq).trans vOwners.2),eq⟩
  have northOrSouth : (outgoingRow a < p.y ∧ p.y < incomingRow b) ∨
      (incomingRow b < p.y ∧ p.y < outgoingRow a) := by
    simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at verticalStep
    rcases verticalStep with positive | negative <;> cases outgoing
    all_goals
      first
      | simp only [vTail,vHead,Bool.false_eq_true,↓reduceIte] at positive
      | simp only [vTail,vHead,Bool.false_eq_true,↓reduceIte] at negative
      omega
  obtain ⟨h,hType,hPorts⟩ : ∃ h : Travel, h.isVertical = false ∧ ∀ flag, rawToward x p h flag = true := by
    rcases rowKind with east | west
    · refine ⟨.east,rfl,?_⟩
      simpa only [show (⟨p.x,outgoingRow i⟩ : GridPoint) = p by cases p; cases east; rfl]
        using eastTrack_ports x i j p.x hArc columnPos beforeBend
    · refine ⟨.west,rfl,?_⟩
      simpa only [show (⟨p.x,incomingRow j⟩ : GridPoint) = p by cases p; cases west; rfl]
        using westTrack_ports x i j p.x hArc columnPos beforeBend
  obtain ⟨v,vType,vPorts⟩ : ∃ v : Travel, v.isVertical = true ∧ ∀ flag, rawToward x p v flag = true := by
    have atLane : (⟨verticalLane (vertexCount x) a b,p.y⟩ : GridPoint) = p := by cases p; cases lane; rfl
    rcases northOrSouth with ⟨vLow,vHigh⟩ | ⟨vLow,vHigh⟩
    · exact ⟨.north,rfl,atLane ▸ northTrack_ports x a b p.y vArc vLow vHigh⟩
    · exact ⟨.south,rfl,atLane ▸ southTrack_ports x a b p.y vArc vLow vHigh⟩
  exact crossingFlow_of_ports x p h v hType vType hPorts vPorts

end TFNP.PlanarPath
