import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute
import TFNP.Reductions.EndOfLineToLeaf.Correctness
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram

/-! # Query a routed arc of the source EndOfLine instance -/

namespace TFNP.PlanarPath

open PTime.Encoding Kuhn LinearFixpoint

def vertexCount (x : EndOfLine.Instance) : Nat := powerFor (2,x.successor.inputs)

def bitsAt (x : EndOfLine.Instance) (v : Nat) : Bits := writeSlot (x.successor.inputs,v)

def vertexNext (x : EndOfLine.Instance) (v : Nat) : Nat :=
  readSlot (x.successor.eval (bitsAt x v))

def vertexPrev (x : EndOfLine.Instance) (v : Nat) : Nat :=
  readSlot (x.predecessor.eval (bitsAt x v))

def activeArc (x : EndOfLine.Instance) (i j : Nat) : Bool :=
  i < vertexCount x && j < vertexCount x && !(i == j) &&
    vertexNext x i == j && vertexPrev x j == i

def horizontalRoute (input : EndOfLine.Instance × GridPoint × GridPoint) : Bool :=
  let (x,p,q) := input
  let i := p.y/6
  if p.y%6 == 0 then
    let j := vertexNext x i
    activeArc x i j && rawRouteEdge (vertexCount x) i j p q
  else if p.y%6 == 3 then
    let j := i
    let i := vertexPrev x j
    activeArc x i j && rawRouteEdge (vertexCount x) i j p q
  else false

def verticalRoute (input : EndOfLine.Instance × GridPoint × GridPoint) : Bool :=
  let (x,p,q) := input
  if p.x == 0 then
    let j := min p.y q.y / 6
    let i := vertexPrev x j
    activeArc x i j && rawRouteEdge (vertexCount x) i j p q
  else
    let (i,j) := laneEnds (vertexCount x) p.x
    activeArc x i j && rawRouteEdge (vertexCount x) i j p q

def unseparatedRoute (input : EndOfLine.Instance × GridPoint × GridPoint) : Bool :=
  let (_,p,q) := input
  if p.y == q.y then horizontalRoute input
  else if p.x == q.x then verticalRoute input
  else false

theorem unseparatedRoute_sound (x : EndOfLine.Instance) (p q : GridPoint)
    (chosen : unseparatedRoute (x,p,q) = true) :
    ∃ i j, activeArc x i j = true ∧ rawRouteEdge (vertexCount x) i j p q = true := by
  unfold unseparatedRoute at chosen
  dsimp only at chosen
  split at chosen
  · unfold horizontalRoute at chosen
    dsimp only at chosen
    split at chosen
    · exact ⟨_,_,Bool.and_eq_true_iff.mp chosen⟩
    · split at chosen
      · exact ⟨_,_,Bool.and_eq_true_iff.mp chosen⟩
      · contradiction
  · split at chosen
    · unfold verticalRoute at chosen
      dsimp only at chosen
      split at chosen
      · exact ⟨_,_,Bool.and_eq_true_iff.mp chosen⟩
      · exact ⟨_,_,Bool.and_eq_true_iff.mp chosen⟩
    · contradiction

private theorem activeArc_next {x : EndOfLine.Instance} {i j : Nat} (chosen : activeArc x i j = true) :
    vertexNext x i = j := by
  simp only [activeArc,Bool.and_eq_true,beq_iff_eq] at chosen
  exact chosen.1.2

private theorem activeArc_prev {x : EndOfLine.Instance} {i j : Nat} (chosen : activeArc x i j = true) :
    vertexPrev x j = i := by
  simp only [activeArc,Bool.and_eq_true,beq_iff_eq] at chosen
  exact chosen.2

theorem unseparatedRoute_complete (x : EndOfLine.Instance) (i j : Nat) (p q : GridPoint)
    (chosen : activeArc x i j = true) (edge : rawRouteEdge (vertexCount x) i j p q = true) :
    unseparatedRoute (x,p,q) = true := by
  let n := vertexCount x
  have data := chosen
  simp only [activeArc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at data
  have inside : j < n := data.1.1.1.2
  have next := activeArc_next chosen
  have prev := activeArc_prev chosen
  have colPositive := verticalLane_pos n i j
  have step := edge
  simp only [rawRouteEdge,segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at step
  rcases step with ((outgoing | lane) | incoming) | stem
  · have row : p.y = q.y := outgoing.1.1.trans outgoing.1.2.symm
    have decode : p.y/6 = i := by rw [outgoing.1.1,outgoingRow]; omega
    have kind : p.y%6 = 0 := by rw [outgoing.1.1,outgoingRow]; omega
    simp only [unseparatedRoute,horizontalRoute,beq_iff_eq.mpr row,↓reduceIte,kind,decode,next,chosen,edge,
      Nat.reduceBEq,Bool.and_self]
  · have width : p.x = q.x := lane.1.1.trans lane.1.2.symm
    have diff : p.y ≠ q.y := by rcases lane.2 with a | b <;> omega
    have nonzero : p.x ≠ 0 := by rw [lane.1.1]; exact colPositive.ne'
    have ends : laneEnds (vertexCount x) p.x = (i,j) := by
      rw [lane.1.1]
      exact laneEnds_verticalLane n i j inside
    simp only [unseparatedRoute,verticalRoute,beq_eq_false_iff_ne.mpr diff,beq_iff_eq.mpr width,
      Bool.false_eq_true,↓reduceIte,beq_eq_false_iff_ne.mpr nonzero,ends,chosen,edge,Bool.and_self]
  · have row : p.y = q.y := incoming.1.1.trans incoming.1.2.symm
    have decode : p.y/6 = j := by rw [incoming.1.1,incomingRow]; omega
    have kind : p.y%6 = 3 := by rw [incoming.1.1,incomingRow]; omega
    simp only [unseparatedRoute,horizontalRoute,beq_iff_eq.mpr row,↓reduceIte,kind,decode,prev,chosen,edge,
      Nat.reduceBEq,Bool.false_eq_true,Bool.and_self]
  · have width : p.x = q.x := stem.1.1.trans stem.1.2.symm
    have diff : p.y ≠ q.y := by rcases stem.2 with a | b <;> omega
    have decode : min p.y q.y / 6 = j := by
      rcases stem.2 with ⟨⟨lo,step⟩,hi⟩ | ⟨⟨lo,step⟩,hi⟩ <;>
        simp only [incomingRow,outgoingRow] at lo hi <;> omega
    simp only [unseparatedRoute,verticalRoute,beq_eq_false_iff_ne.mpr diff,stem.1.1,stem.1.2,
      Bool.false_eq_true,↓reduceIte,beq_self_eq_true,decode,prev,chosen,Bool.true_and]
    simpa only [stem.1.1,stem.1.2] using edge

ptime_compile unseparatedRoute

end TFNP.PlanarPath
