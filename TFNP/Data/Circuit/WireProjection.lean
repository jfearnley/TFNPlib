import TFNP.Data.Circuit.Conditional

/-!
# Projection onto ordered Boolean input wires

A projection may reorder or repeat input wires. Its checked output
list can be used as the arguments to a subcircuit.
-/

namespace TFNP.BooleanCircuit

def wireProjection (input : List Unit × List Nat) : BooleanCircuit :=
  (identityFor input.1).withOutputs input.2

theorem identityFor_wires (ports : List Unit) (v : Bits) (width : v.length = ports.length) :
    (identityFor ports).wires v = v := by
  have size : ((identityFor ports).wires v).length = ports.length := by
    rw [wires_length]
    simp [identityFor]
  have evaluate : (List.range ports.length).map (readWire ((identityFor ports).wires v)) = v :=
    identityFor_eval ports v width
  rw [← size, readRange] at evaluate
  exact evaluate

theorem wireProjection_valid (ports : List Unit) (wires : List Nat)
    (ready : ∀ pin ∈ wires, pin < ports.length) :
    (wireProjection (ports,wires)).valid = true := by
  apply withOutputs_valid _ _ (identityFor_valid ports)
  intro pin present
  have count : (identityFor ports).gates.length = ports.length := by simp [identityFor]
  exact count ▸ ready pin present

theorem wireProjection_eval (ports : List Unit) (wires : List Nat) (inputs : Bits)
    (width : inputs.length = ports.length) :
    (wireProjection (ports,wires)).eval inputs = wires.map (readWire inputs) := by
  change wires.map (readWire ((identityFor ports).wires inputs)) = _
  rw [identityFor_wires ports inputs width]

def wireBank (axes : List Unit) (start : Nat) : List Nat :=
  (List.range axes.length).map (start + ·)

theorem wireBank_read (axes : List Unit) (start : Nat) (inputs : Bits) (values : Fin axes.length → Bool)
    (bank : ∀ i : Fin axes.length, readWire inputs (start+i.val) = values i) :
    (wireBank axes start).map (readWire inputs) = List.ofFn values := by
  apply List.ext_getElem
  · simp [wireBank]
  · intro i left right
    have inside : i < axes.length := by simpa only [List.length_ofFn] using right
    simp only [wireBank,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact bank ⟨i,inside⟩

ptime_compile wireProjection
ptime_compile wireBank

end TFNP.BooleanCircuit
