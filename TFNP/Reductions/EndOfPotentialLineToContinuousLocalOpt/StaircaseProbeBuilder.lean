import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses
import TFNP.Reductions.LinearFixpointToEndOfLine.GridCircuitBuilder

/-! # Certified wiring for the staircase probe circuit -/

namespace TFNP.MeteredSubdivision

open PTime PTime.Encoding PTime.TM BooleanCircuit MachineWindow LinearFixpoint

def staircaseProbePrefix (x : EndOfPotentialLine.Instance) : Bits :=
  false :: EndOfPotentialLine.Instance.binaryEncoding.encode x

def staircaseProbeSource (x : EndOfPotentialLine.Instance) : GridSourceData :=
  (staircaseProbePrefix x,staircaseProbeAxes x)

def staircaseProbeOutputAxes : List Unit := List.replicate 45 ()

def prependStaircaseHeader (bits : Bits) : Bits := false :: bits

def completeStaircaseProbeData (input : GridCircuitData × GridSourceData) : GridCircuitData :=
  let (static,src) := input
  let (header,pins) := src
  { static with
    encodedCircuit := header
    wireAxes := pins
    inputAxes := header.map (fun _ => ()) ++ pins.flatMap (fun _ => [(),(),(),()]) ++ [()] }

def staircaseProbeWithClock (input : GridCircuitData × List Unit) : BooleanCircuit :=
  let (data,clock) := input
  let shape : Shape := ⟨data.inputAxes,data.states,data.tapes,clock ++ staircaseProbeOutputAxes⟩
  let front := wireListFormat (data.wireAxes,data.encodedCircuit)
  front.plug (machineCircuit (shape,data.entry,data.dispatch,staircaseProbeOutputAxes))

theorem completeStaircaseProbeData_pinCount (data : GridCircuitData) (x : EndOfPotentialLine.Instance) :
    (completeStaircaseProbeData (data,staircaseProbeSource x)).wireAxes.length = 2*staircaseProbeWidth x :=
  staircaseProbeAxes_length x

private theorem frame_run_width (pins : List Unit) :
    (pins.flatMap (fun _ => [(),(),(),()])).length = 4*pins.length := by
  induction pins with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih,Nat.mul_succ]
    omega

theorem staircaseProbe_inputAxes_length (data : GridCircuitData) (x : EndOfPotentialLine.Instance) (w : Bits)
    (width : w.length = (staircaseProbeAxes x).length) :
    (completeStaircaseProbeData (data,staircaseProbeSource x)).inputAxes.length =
      (staircaseProbePrefix x ++ encodeList encodeBool w).length := by
  simp only [completeStaircaseProbeData,staircaseProbeSource,List.length_append,List.length_cons,List.length_nil,
    List.length_map,frame_run_width,encodeBoolList_length,width]
  omega

ptime_compile prependStaircaseHeader
ptime_compile completeStaircaseProbeData
ptime_compile staircaseProbeWithClock

end TFNP.MeteredSubdivision
