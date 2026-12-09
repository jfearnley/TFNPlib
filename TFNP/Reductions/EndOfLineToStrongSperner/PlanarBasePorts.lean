import TFNP.Reductions.EndOfLineToStrongSperner.ActivePlanarRoute

/-! # At an original grid vertex, each incident route encodes a source arc -/

namespace TFNP.PlanarPath

theorem route_leaves_base (x : EndOfLine.Instance) (v : Nat) :
    unseparatedRoute (x,base v,⟨1,6*v⟩) = activeArc x v (vertexNext x v) := by
  have pos := verticalLane_pos (vertexCount x) v (vertexNext x v)
  have colAtLeast : 1 ≤ verticalLane (vertexCount x) v (vertexNext x v) := pos
  have div : (6*v)/6 = v := by omega
  have mod : (6*v)%6 = 0 := by omega
  simp only [unseparatedRoute,base,beq_self_eq_true,↓reduceIte,horizontalRoute,div,mod]
  have edge : rawRouteEdge (vertexCount x) v (vertexNext x v) ⟨0,6*v⟩ ⟨1,6*v⟩ = true := by
    simp [rawRouteEdge,outgoingRow,segmentEdge,colAtLeast]
  rw [edge,Bool.and_true]

theorem route_enters_base (x : EndOfLine.Instance) (v : Nat) :
    unseparatedRoute (x,⟨0,6*v+1⟩,base v) = activeArc x (vertexPrev x v) v := by
  have div : (6*v)/6 = v := by omega
  have different : (6*v+1 == 6*v) = false := beq_eq_false_iff_ne.mpr (by omega)
  have near : min (6*v+1) (6*v) = 6*v := by omega
  simp only [unseparatedRoute,base,different,Bool.false_eq_true,↓reduceIte,beq_self_eq_true,
    verticalRoute,near,div]
  have edge : rawRouteEdge (vertexCount x) (vertexPrev x v) v ⟨0,6*v+1⟩ ⟨0,6*v⟩ = true := by
    simp [rawRouteEdge,outgoingRow,incomingRow,segmentEdge]
  rw [edge,Bool.and_true]

theorem route_cannot_enter_from_east (x : EndOfLine.Instance) (v : Nat) :
    unseparatedRoute (x,⟨1,6*v⟩,base v) = false := by
  have div : (6*v)/6 = v := by omega
  have mod : (6*v)%6 = 0 := by omega
  have pos : 0 < verticalLane (vertexCount x) v (vertexNext x v) := verticalLane_pos ..
  simp [unseparatedRoute,base,horizontalRoute,div,mod,rawRouteEdge,outgoingRow,incomingRow,segmentEdge]
  omega

theorem route_cannot_leave_to_north (x : EndOfLine.Instance) (v : Nat) :
    unseparatedRoute (x,base v,⟨0,6*v+1⟩) = false := by
  have div : (6*v)/6 = v := by omega
  have pos : 0 < verticalLane (vertexCount x) (vertexPrev x v) v := verticalLane_pos ..
  have distinct : (6*v == 6*v+1) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [unseparatedRoute,base,verticalRoute,div,distinct,rawRouteEdge,outgoingRow,incomingRow,segmentEdge,pos.ne']
  omega

end TFNP.PlanarPath
