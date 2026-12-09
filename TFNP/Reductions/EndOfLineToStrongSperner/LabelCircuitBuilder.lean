import TFNP.Data.Circuit.ClockTicks
import TFNP.Data.Circuit.MachineCompiler
import TFNP.Data.Circuit.WireListFormat
import TFNP.Problems.StrongSperner
import TFNP.Reductions.EndOfLineToStrongSperner.FoldSchedule

/-! # Assemble the clocked Boolean labeling circuit -/

namespace TFNP.PlanarPath

open PTime.Encoding BooleanCircuit MachineWindow

def unarySide : List Unit := [(),(),(),(),(),(),(),()]

def labelAxesOfSchedule (schedule : Nat × List FoldStep) : List Unit :=
  let axes := schedule.2.map (fun _ => ())
  axes ++ axes ++ [(),()]

def labelWireAxes (axes : List Unit) : List Unit := axes.flatMap (fun _ => unarySide)

theorem labelWireAxes_length (axes : List Unit) : (labelWireAxes axes).length = 8*axes.length := by
  induction axes with
  | nil => rfl
  | cons _ rest ih =>
    simp only [labelWireAxes] at ih
    simp only [labelWireAxes,List.flatMap_cons,List.length_append,List.length_cons]
    rw [ih]
    change 8+8*rest.length = 8*(rest.length+1)
    omega

structure LabelCircuitData where
  encodedSource : Bits
  axes : List Unit
  wires : List Unit
  encodedAxes : List Unit
  states : List Unit
  tapes : List Unit
  entry : Nat
  dispatch : BooleanCircuit
  deriving BinaryEncoding

abbrev LabelSourceData := Bits × List Unit

def completeLabelCircuitData (input : LabelCircuitData × LabelSourceData) : LabelCircuitData :=
  let (machine,source,axes) := input
  let wires := labelWireAxes axes
  let head := false :: source
  { machine with
    encodedSource := head
    axes := axes
    wires := wires
    encodedAxes := head.map (fun _ => ()) ++ wires.flatMap (fun _ => [(),(),(),()]) ++ [()] }

def labelClockAxes (data : LabelCircuitData) : List Unit := data.encodedAxes

def buildLabelCircuit (input : LabelCircuitData × List Unit) : StrongSperner.Instance :=
  let (data,clock) := input
  let shape : Shape := ⟨data.encodedAxes,data.states,data.tapes,clock ++ data.axes⟩
  let machine := machineCircuit (shape,data.entry,data.dispatch,data.axes)
  let formatter := wireListFormat (data.wires,data.encodedSource)
  ⟨unarySide,data.axes,formatter.plug machine⟩

end TFNP.PlanarPath
