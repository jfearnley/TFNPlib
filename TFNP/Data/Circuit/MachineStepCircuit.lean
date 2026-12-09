import TFNP.Data.Circuit.WindowUpdateCircuit

/-! # A circuit for one transition of a fixed finite machine -/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

def machineStepCircuit (input : Shape × BooleanCircuit) : BooleanCircuit :=
  let (s,dispatch) := input
  let action := (observationCircuit s).plug dispatch
  let save := (identityFor s.ports).parallel action
  let frame := save.parallel (constantFor s.ports [false])
  frame.plug (windowUpdateCircuit s)

theorem machineStepCircuit_correct (s : Shape)
    (code : Code s.tapes.length (Fin s.states.length)) {input : Bits}
    (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (room : w.output.length < s.clock.length) :
    (machineStepCircuit (s,machineDispatch code)).valid = true ∧
      (machineStepCircuit (s,machineDispatch code)).inputWidth = s.ports.length ∧
      (machineStepCircuit (s,machineDispatch code)).outputWidth = s.ports.length ∧
      (machineStepCircuit (s,machineDispatch code)).eval w.encode = (w.step code).encode := by
  let observe := observationCircuit s
  let dispatch := machineDispatch code
  let action := observe.plug dispatch
  let save := (identityFor s.ports).parallel action
  let frame := save.parallel (constantFor s.ports [false])
  let a := observedAction code w.observation
  have oldSize : w.encode.length = s.ports.length := by rw [Window.encode_length,Shape.ports_size,width]
  have read := observationCircuit_window s width w
  have instruction := machineDispatch_correct code w.observation
  have observeOut : observe.outputWidth = dispatch.inputWidth := by
    rw [← eval_length observe w.encode,read.2,observationBits_length,instruction.2.1]
  have actionValid := valid_plug observe dispatch read.1 instruction.1 observeOut
  have actionBits : action.eval w.encode = actionBits a := by
    rw [eval_plug _ _ _ read.1 instruction.1 observeOut,read.2]
    exact instruction.2.2.2
  have keep := parallel_correct (identityFor s.ports) action w.encode (identityFor_valid _)
    actionValid rfl oldSize
  have appendFlag := parallel_correct save (constantFor s.ports [false]) w.encode keep.1
    (constantFor_valid _ _) rfl oldSize
  have live : frame.eval w.encode = liveBits w a := by
    rw [appendFlag.2,keep.2,identityFor_eval _ _ oldSize,actionBits,constantFor_eval]
    rfl
  have update := windowUpdateCircuit_correct s width w a room
  have connection : frame.outputWidth = (windowUpdateCircuit s).inputWidth := by
    rw [← frame.eval_length w.encode,live,liveBits_width width w a]
    rfl
  have formed := valid_plug _ _ appendFlag.1 update.1 connection
  have updated : (machineStepCircuit (s,machineDispatch code)).eval w.encode = (w.step code).encode := by
    change (frame.plug (windowUpdateCircuit s)).eval w.encode = _
    rw [eval_plug _ _ _ appendFlag.1 update.1 connection,live,update.2,w.step_action code]
  refine ⟨formed,rfl,?_ ,updated⟩
  rw [← eval_length _ w.encode,updated,Window.encode_length,Shape.ports_size,width]

ptime_compile machineStepCircuit

end TFNP.MachineWindow
