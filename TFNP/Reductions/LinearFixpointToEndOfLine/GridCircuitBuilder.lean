import TFNP.Data.Circuit.MachineCompiler
import TFNP.Data.Circuit.WireListFormat
import TFNP.Problems.EndOfLine

/-! # A pair of circuits from the fixed-width grid machine -/

namespace TFNP.LinearFixpoint

open PTime PTime.Encoding BooleanCircuit MachineWindow

structure GridCircuitData where
  encodedCircuit : Bits
  wireAxes : List Unit
  inputAxes : List Unit
  states : List Unit
  tapes : List Unit
  entry : Nat
  dispatch : BooleanCircuit
  deriving BinaryEncoding

def gridCircuitsWithClock (input : GridCircuitData × List Unit) : EndOfLine.Instance :=
  let (data,clock) := input
  let shape : Shape := ⟨data.inputAxes,data.states,data.tapes,clock ++ data.wireAxes⟩
  let machine := machineCircuit (shape,data.entry,data.dispatch,data.wireAxes)
  let start := fun outgoing => wireListFormat (data.wireAxes,
    [false] ++ data.encodedCircuit ++ [false,outgoing])
  ⟨(start true).plug machine,(start false).plug machine⟩

ptime_compile gridCircuitsWithClock

abbrev GridSourceData := Bits × List Unit

def completeGridCircuitData (input : GridCircuitData × GridSourceData) : GridCircuitData :=
  let (constant,data) := input
  let encoded := [false] ++ data.1 ++ [false,false]
  { constant with
    encodedCircuit := data.1
    wireAxes := data.2
    inputAxes := encoded.map (fun _ => ()) ++ data.2.flatMap (fun _ => [(),(),(),()]) ++ [()] }

def circuitClockAxes (data : GridCircuitData) : List Unit := data.inputAxes

ptime_encoding gridSourceDataEncoding : GridSourceData
ptime_encoding gridCircuitDataEncoding : GridCircuitData
ptime_encoding gridCircuitSourceFrameEncoding : GridCircuitData × GridSourceData
ptime_encoding gridClockFrameEncoding : GridCircuitData × List Unit

ptime_compile completeGridCircuitData
ptime_compile circuitClockAxes

end TFNP.LinearFixpoint
