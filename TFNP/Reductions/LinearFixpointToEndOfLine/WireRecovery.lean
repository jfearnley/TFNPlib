import TFNP.Reductions.LinearFixpointToEndOfLine.GridSearch
import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyVertex

/-!
# Recovering a point directly from an endpoint's wires

The answer map only needs the corner of the endpoint's grid cell.
It can read the corner slots, compute their adjacent differences, and
recover the exact rational point using ordinary lists.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

def wireKey (c : Circuit) (input : Bits) : Kuhn.GridKey :=
  Kuhn.GridKey.fromSlots c.inputs.length
    (Kuhn.decodeSlots (gridSlotWidth c) (2*c.inputs.length+1) input)

def wireSample (c : Circuit) (input : Bits) : List Rational :=
  let key := wireKey c input
  let mesh := gridMesh c
  let coord := Kuhn.keyVertexWeights (key.origin,key.order,0)
  samplePoint mesh (coord.map (min mesh))

def recoverWireAnswer (x : Instance) (input : Bits) : Answer :=
  if !x.valid then .invalidInstance
  else if 0 < x.circuit.inputs.length then recoverCircuitAnswer x.circuit (wireSample x.circuit input)
  else recoverCircuitAnswer x.circuit []

theorem wireKey_of_cell (c : Circuit) (input : Bits) (cell : Kuhn.GridCell c.inputs.length (gridSide c))
    (decodes : Kuhn.decodeGridBits c.inputs.length (gridSide c) (gridSlotWidth c) input = some cell) :
    wireKey c input = cell.key := by
  have representation := Kuhn.bits_of_decodeGridBits decodes
  have eachFits (v : Nat) (present : v ∈ cell.key.slots c.inputs.length) :
      v < 2^gridSlotWidth c := by
    rcases cell.slot_bound v present with bound | bound
    · exact bound.trans_lt (gridSlot_dimension_fits c)
    · have small := bound.trans_le (gridSlot_side_fits c)
      exact_mod_cast small
  have slots := Kuhn.decodeSlots_encodeSlots (gridSlotWidth c) _ eachFits
  rw [cell.slots_length] at slots
  rw [← representation]
  unfold wireKey Kuhn.GridCell.bits
  rw [slots, cell.fromSlots_key]

theorem wireSample_of_cell (c : Circuit) (input : Bits) (cell : Kuhn.GridCell c.inputs.length (gridSide c))
    (decodes : Kuhn.decodeGridBits c.inputs.length (gridSide c) (gridSlotWidth c) input = some cell) :
    wireSample c input = gridEndpointPoint c cell := by
  unfold wireSample gridEndpointPoint kuhnPoint kuhnCoordinates gridCoordinates
  dsimp only
  rw [wireKey_of_cell c input cell decodes]
  rw [show Kuhn.keyVertexWeights (cell.key.origin,cell.key.order,0) =
      List.ofFn (fun j => (Kuhn.weight (cell.simplex.vertex 0) j).toNat) from cell.keyVertexWeights_correct 0,
    List.map_ofFn]
  rfl

theorem recoverWireAnswer_of_EndOfLine (x : Instance) (valid : x.valid = true)
    (dimension : 0 < x.circuit.inputs.length) (y : EndOfLine.Instance) (yValid : y.valid = true)
    (width : y.successor.inputWidth = gridWireWidth x.circuit)
    (next : ∀ w, w.length = gridWireWidth x.circuit → y.successor.eval w = gridTransition x.circuit w true)
    (prev : ∀ w, w.length = gridWireWidth x.circuit → y.predecessor.eval w = gridTransition x.circuit w false)
    (a : EndOfLine.Answer) (accepted : EndOfLine.IsSolution y a) :
    ∃ w, a = .vertex w ∧ IsSolution x (recoverWireAnswer x w) := by
  obtain ⟨w,rfl,solution⟩ := recoverGridAnswer_of_EndOfLine x valid dimension y yValid width next prev a accepted
  cases decoded : Kuhn.decodeGridBits x.circuit.inputs.length (gridSide x.circuit) (gridSlotWidth x.circuit) w with
  | none =>
    simp [recoverGridAnswer, valid, dimension, decoded, IsSolution, check] at solution
  | some cell =>
    refine ⟨w,rfl, ?_⟩
    simpa only [recoverGridAnswer, recoverWireAnswer, valid, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, dimension, decoded, wireSample_of_cell x.circuit w cell decoded] using solution

end TFNP.LinearFixpoint
