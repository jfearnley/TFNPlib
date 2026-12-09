import TFNP.Data.Circuit.ClockTicks
import TFNP.Data.Circuit.MachineClock
import TFNP.Data.Circuit.WireListFormat
import TFNP.Reductions.LinearFixpointToEndOfLine.GridTransitionBatch

/-! # Typed grid transition machines with fixed circuit input framing -/

namespace TFNP.LinearFixpoint

open RationalCircuit Kuhn PTime PTime.Encoding PTime.TM BooleanCircuit

def gridWireAxes (c : Circuit) : List Unit :=
  ((() :: c.inputs) ++ c.inputs).flatMap fun _ => gridTicks c

theorem gridWireAxes_length (c : Circuit) : (gridWireAxes c).length = gridWireWidth c := by
  have flat (xs ys : List Unit) : (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
    induction xs with
    | nil => simp
    | cons x tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [gridWireAxes,flat,List.length_append,List.length_cons,gridTicks_length,gridWireWidth,Nat.two_mul]
  rw [show c.inputs.length+1+c.inputs.length = c.inputs.length+c.inputs.length+1 by omega]

def gridPrefix (c : Circuit) (outgoing : Bool) : Bits :=
  [false] ++ Circuit.binaryEncoding.encode c ++ [false,outgoing]

theorem gridTransitionOutputEncoding_agrees (wires : Bits) :
    gridTransitionOutputEncoding.encode wires = encodeList encodeBool wires := by
  induction wires with
  | nil => rfl
  | cons b tail ih =>
    change constructor 1 (encodeBool b ++ (gridTransitionOutputEncoding.encode tail ++ [])) = _
    rw [ih,List.append_nil]
    rfl

theorem gridMachineInput_eq (c : Circuit) (outgoing : Bool) (wires : Bits) :
    gridTransitionInputEncoding.encode (c,outgoing,wires) =
      gridPrefix c outgoing ++ encodeList encodeBool wires := by
  change constructor 0 (Circuit.binaryEncoding.encode c ++
    (constructor 0 (encodeBool outgoing ++ (gridTransitionOutputEncoding.encode wires ++ [])) ++ [])) = _
  simp only [constructor,encodeNat_zero,gridPrefix,encodeBool,gridTransitionOutputEncoding_agrees,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

def gridMachineInputCircuit (input : Circuit × Bool) : BooleanCircuit :=
  wireListFormat (gridWireAxes input.1,gridPrefix input.1 input.2)

theorem gridMachineInputCircuit_correct (c : Circuit) (outgoing : Bool) (wires : Bits)
    (width : wires.length = gridWireWidth c) :
    (gridMachineInputCircuit (c,outgoing)).valid = true ∧
      (gridMachineInputCircuit (c,outgoing)).eval wires = gridTransitionInputEncoding.encode (c,outgoing,wires) := by
  have correct := wireListFormat_correct (gridWireAxes c) (gridPrefix c outgoing) wires
    (width.trans (gridWireAxes_length c).symm)
  exact ⟨correct.1,correct.2.trans (gridMachineInput_eq c outgoing wires).symm⟩

noncomputable def gridRawMachineCertificate :
    @Certificate GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding (fun _ => Raw.encoding)
      gridTransitionBatchProgram :=
  (Raw.deserializeBoolList gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees).comp
    gridTransitionBatchCertificate

def gridEncodedAxes (input : Circuit × Bool) : List Unit :=
  (gridPrefix input.1 input.2).map (fun _ => ()) ++
    (gridWireAxes input.1).flatMap (fun _ => [(),(),(),()]) ++ [()]

theorem gridEncodedAxes_length (c : Circuit) (outgoing : Bool) (wires : Bits)
    (width : wires.length = gridWireWidth c) :
    (gridEncodedAxes (c,outgoing)).length = (gridTransitionInputEncoding.encode (c,outgoing,wires)).length := by
  rw [gridMachineInput_eq,List.length_append,encodeBoolList_length]
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(),(),(),()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  simp only [gridEncodedAxes,List.length_append,List.length_map,List.length_singleton,four,gridWireAxes_length,width]
  omega

ptime_compile gridWireAxes

end TFNP.LinearFixpoint
