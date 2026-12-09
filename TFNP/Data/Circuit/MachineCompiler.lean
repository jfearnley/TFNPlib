import TFNP.Data.Circuit.MachineStepCircuit
import TFNP.Data.Circuit.MachineInitializer
import TFNP.Data.Circuit.MachineOutputCircuit
import TFNP.Data.Circuit.ClockedCircuit

/-!
# Compile a fixed finite machine with a unary clock

The same Boolean layer is used at every clock tick. The circuit
initializer copies the supplied input onto the read-only tape, and
the final circuit reads the required number of output wires.
-/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

def machineCircuit (input : Shape × Nat × BooleanCircuit × List Unit) : BooleanCircuit :=
  let (s,entry,dispatch,outputs) := input
  clockedCircuit (initialCircuit (s,entry),machineStepCircuit (s,dispatch),
    outputCircuit (s,outputs),s.clock)

private theorem replicate_units (outputs : List Unit) : List.replicate outputs.length () = outputs := by
  induction outputs with
  | nil => rfl
  | cons one rest ih =>
    cases one
    simp only [List.length_cons,List.replicate_succ,ih]

theorem machineCircuit_correct (s : Shape) (code : Code s.tapes.length (Fin s.states.length))
    (input output : Bits) (inputWidth : input.length = s.input.length)
    (outputs : List Unit) (outputWidth : output.length = outputs.length)
    (room : outputs.length ≤ s.clock.length) (nonempty : 0 < s.clock.length) (space : Nat)
    (runs : code.machine.ComputesInTimeAndSpace input output s.clock.length space) :
    (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).valid = true ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).inputWidth = input.length ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).outputWidth = output.length ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).eval input = output := by
  let initial := initialCircuit (s,code.entry.val)
  let advance := machineStepCircuit (s,machineDispatch code)
  let finish := outputCircuit (s,outputs)
  let window := Window.init (k := s.tapes.length) code.entry input s.clock.length
  have start := initialCircuit_correct s code.entry input inputWidth
  have layer := machineStepCircuit_correct s code inputWidth window (show window.output.length < _ from nonempty)
  have lastValid := (outputCircuit_correct s outputs room inputWidth window).1
  have initConnection : initial.outputWidth = advance.inputWidth := by
    rw [← eval_length initial input,start.2,Window.encode_length,layer.2.1,Shape.ports_size,inputWidth]
  have layerWidth : advance.inputWidth = advance.outputWidth := layer.2.1.trans layer.2.2.1.symm
  have lastConnection : advance.inputWidth = finish.inputWidth := layer.2.1
  have finalWidth : finish.outputWidth = outputs.length := by
    simp [finish,outputCircuit,wireProjection,withOutputs,wireBank,BooleanCircuit.outputWidth]
  have finalRead (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) :
      finish.eval w.encode = fitBits (List.replicate finish.outputWidth ()) w.output := by
    rw [finalWidth,replicate_units]
    exact (outputCircuit_correct s outputs room inputWidth w).2
  have clocked := clockedCircuit_correct code input output s.clock space runs initial advance finish input
    start.1 layer.1 lastValid initConnection layerWidth lastConnection start.2
    (fun w h => (machineStepCircuit_correct s code inputWidth w h).2.2.2)
    finalRead (outputWidth.trans finalWidth.symm)
  refine ⟨clocked.1,inputWidth.symm,?_,clocked.2⟩
  change (clockedCircuit (initial,advance,finish,s.clock)).outputWidth = _
  rw [← eval_length _ input,clocked.2]

ptime_compile machineCircuit

end TFNP.MachineWindow
