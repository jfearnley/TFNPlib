import TFNP.Data.BitSlots
import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyCheck
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridBits
import TFNP.Reductions.LinearFixpointToEndOfLine.MeshPowerBound

/-!
# Fixed-width grid slots with PTime certificates

Every list sweep is controlled by its ordinary list input. Natural
fields carry the data within a slot, and unary lists carry the number
and width of slots.
-/

namespace TFNP.Kuhn

def gridTicks (c : RationalCircuit.Circuit) : List Unit :=
  LinearFixpoint.meshTicks c ++ c.inputs ++ [()]

theorem gridTicks_length (c : RationalCircuit.Circuit) : (gridTicks c).length = LinearFixpoint.gridSlotWidth c := by
  simp only [gridTicks, LinearFixpoint.gridSlotWidth, List.length_append, LinearFixpoint.meshTicks_length,
    List.length_cons, List.length_nil, Nat.zero_add]

private def padFor (axes : List Unit) (values : List Nat) : List Nat :=
  values ++ (axes.drop values.length).map fun _ => 0

private theorem padFor_eq (axes : List Unit) (values : List Nat) :
    padFor axes values = GridKey.pad axes.length values := by
  have zeros (xs : List Unit) : xs.map (fun _ => (0 : Nat)) = List.replicate xs.length 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
  simp only [padFor,GridKey.pad,zeros,List.length_drop]

def packKey (input : List Unit × List Unit × GridKey) : List Bool :=
  let (axes,width,key) := input
  writeSlots (width,key.origin.length :: (padFor axes key.origin ++ padFor axes key.order))

theorem packKey_eq (axes width : List Unit) (key : GridKey) :
    packKey (axes,width,key) = encodeSlots width.length (key.slots axes.length) := by
  simp only [packKey, GridKey.slots, writeSlots_eq, padFor_eq]

def unpackKey (input : List Unit × List Unit × List Bool) : GridKey :=
  let (axes,width,bits) := input
  GridKey.fromSlots axes.length (readSlots (width, () :: axes ++ axes, bits))

theorem unpackKey_eq (axes width : List Unit) (bits : List Bool) :
    unpackKey (axes,width,bits) =
      GridKey.fromSlots axes.length (decodeSlots width.length (2*axes.length+1) bits) := by
  simp only [unpackKey, readSlots_eq, List.length_cons, List.length_append, Nat.two_mul]
  rw [show axes.length + 1 + axes.length = axes.length + axes.length + 1 by omega]

ptime_compile gridTicks
ptime_compile packKey
ptime_compile unpackKey

end TFNP.Kuhn
