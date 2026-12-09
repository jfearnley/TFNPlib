import TFNP.Reductions.TuckerToLeaf.FaceWires

/-! # Two candidate neighbor slots for the Leaf circuit -/

namespace TFNP.Tucker

open PTime.Encoding

def graphCandidates (input : Instance × Bits) : List LatticeFace :=
  let (x, bits) := input
  let face := decodeFace (x, bits)
  if encodeFace (x, face) == bits then incidentFaces (x, face) else []

def graphNeighbor (input : Instance × Bits × Nat) : Bits :=
  let (x, bits, slot) := input
  match (graphCandidates (x, bits))[slot]? with
  | some face => encodeFace (x, face)
  | none => bits

def graphNeighborWires (input : Instance × Bits) : Bits :=
  let (x, bits) := input
  match graphCandidates (x, bits) with
  | [] => bits ++ bits
  | [first] => encodeFace (x, first) ++ bits
  | first :: second :: _ => encodeFace (x, first) ++ encodeFace (x, second)

def graphWireOutputs (x : Instance) : List Unit := faceWirePorts x ++ faceWirePorts x

theorem graphNeighborWires_eq (x : Instance) (bits : Bits) :
    graphNeighborWires (x, bits) = graphNeighbor (x, bits, 0) ++ graphNeighbor (x, bits, 1) := by
  simp only [graphNeighborWires, graphNeighbor]
  cases graphCandidates (x, bits) with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

theorem graphNeighbor_length (x : Instance) (bits : Bits) (slot : Nat) (width : bits.length = (faceWirePorts x).length) :
    (graphNeighbor (x, bits, slot)).length = (faceWirePorts x).length := by
  simp only [graphNeighbor]
  split
  · exact encodeFace_length _ _
  · exact width

theorem graphNeighborWires_length (x : Instance) (bits : Bits) (width : bits.length = (faceWirePorts x).length) :
    (graphNeighborWires (x, bits)).length = (graphWireOutputs x).length := by
  simp only [graphNeighborWires_eq, List.length_append, graphNeighbor_length x bits _ width, graphWireOutputs]

ptime_encoding graphNeighborInputEncoding : Instance × Bits

ptime_compile faceWirePorts as faceWirePorts
ptime_compile graphWireOutputs
ptime_compile graphNeighborWires

end TFNP.Tucker
