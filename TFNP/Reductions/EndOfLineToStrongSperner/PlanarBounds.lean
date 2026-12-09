import TFNP.Reductions.EndOfLineToStrongSperner.PlanarPathColor

/-! # The scaled planar routes stay away from the outer faces -/

namespace TFNP.PlanarPath

private theorem segment_end_bound {a b p q : Nat} (edge : segmentEdge a b p q = true) :
    p ≤ max a b ∧ q ≤ max a b := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge
  rcases edge with ⟨⟨_,_⟩,_⟩ | ⟨⟨_,_⟩,_⟩ <;> omega

private theorem lane_bound {n i j : Nat} (iLt : i < n) (jLt : j < n) : verticalLane n i j ≤ 3*n*n := by
  have bound : n*i+j+1 ≤ n*n := calc
    n*i+j+1 = n*i+(j+1) := by omega
    _ ≤ n*i+n := Nat.add_le_add_left (Nat.succ_le_of_lt jLt) _
    _ = n*(i+1) := by ring
    _ ≤ n*n := Nat.mul_le_mul_left n (Nat.succ_le_of_lt iLt)
  unfold verticalLane laneIndex
  rw [Nat.mul_assoc]
  omega

theorem rawRoute_box (x : EndOfLine.Instance) (p q : GridPoint) (retained : unseparatedRoute (x,p,q) = true) :
    p.x ≤ 3*vertexCount x*vertexCount x ∧ q.x ≤ 3*vertexCount x*vertexCount x ∧
    p.y ≤ 6*vertexCount x ∧ q.y ≤ 6*vertexCount x := by
  obtain ⟨i,j,arc,edge⟩ := unseparatedRoute_sound x p q retained
  let n := vertexCount x
  simp only [activeArc,Bool.and_eq_true,decide_eq_true_eq] at arc
  have iLt : i < n := arc.1.1.1.1
  have jLt : j < n := arc.1.1.1.2
  have col := lane_bound iLt jLt
  have outI : outgoingRow i ≤ 6*n := by unfold outgoingRow; omega
  have inJ : incomingRow j ≤ 6*n := by unfold incomingRow; omega
  have outJ : outgoingRow j ≤ 6*n := by unfold outgoingRow; omega
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨ly,ry⟩,e⟩ | ⟨⟨lx,rx⟩,e⟩) | ⟨⟨ly,ry⟩,e⟩) | ⟨⟨lx,rx⟩,e⟩
  · have b := segment_end_bound e
    simp only [Nat.zero_le,max_eq_right] at b
    exact ⟨b.1.trans col,b.2.trans col,ly ▸ outI,ry ▸ outI⟩
  · have b := segment_end_bound e
    exact ⟨lx ▸ col,rx ▸ col,b.1.trans (max_le outI inJ),b.2.trans (max_le outI inJ)⟩
  · have b := segment_end_bound e
    simp only [Nat.zero_le,max_eq_left] at b
    exact ⟨b.1.trans col,b.2.trans col,ly ▸ inJ,ry ▸ inJ⟩
  · have b := segment_end_bound e
    exact ⟨lx ▸ Nat.zero_le _,rx ▸ Nat.zero_le _,b.1.trans (max_le inJ outJ),b.2.trans (max_le inJ outJ)⟩

theorem scaledRawRoute_box (x : EndOfLine.Instance) (p q : GridPoint) (retained : unseparatedRoute (x,p,q) = true) :
    3*p.x+8 < planarSide x ∧ 3*q.x+8 < planarSide x ∧
    3*p.y+8 < planarSide x ∧ 3*q.y+8 < planarSide x := by
  let n := vertexCount x
  have box := rawRoute_box x p q retained
  have width : 9*n*n+8 < planarSide x := by unfold planarSide; change 9*n*n+8 < 20*(n+1)*(n+1); nlinarith
  have height : 18*n+8 < planarSide x := by unfold planarSide; change 18*n+8 < 20*(n+1)*(n+1); nlinarith
  change p.x ≤ 3*n*n ∧ q.x ≤ 3*n*n ∧ p.y ≤ 6*n ∧ q.y ≤ 6*n at box
  exact ⟨by nlinarith [box.1],by nlinarith [box.2.1],by omega,by omega⟩

end TFNP.PlanarPath
