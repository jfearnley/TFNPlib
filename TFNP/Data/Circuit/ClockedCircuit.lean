import TFNP.Data.Circuit.Unroll
import TFNP.Data.Circuit.MachineClock

/-!
# Assembling a clocked machine circuit

The initializer, transition layer, and output projection are separate
circuits. Repeating a verified transition layer and projecting its
final state returns the clocked machine's output.
-/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

def clockedCircuit (input : BooleanCircuit × BooleanCircuit × BooleanCircuit × List Unit) : BooleanCircuit :=
  let (initial,advance,finish,clock) := input
  (repeatFrom (initial,advance,clock)).plug finish

private theorem Window.step_output_bound {k states radius : Nat} {input : Bits}
    (code : Code k (Fin states)) (w : Window k (Fin states) input radius) :
    (w.step code).output.length ≤ w.output.length+1 := by
  rw [w.step_action code, Window.apply]
  cases (observedAction code w.observation).output <;> simp

private theorem Window.iterate_output_bound {k states radius : Nat} {input : Bits}
    (code : Code k (Fin states)) (elapsed : Nat) :
    (((Window.step code)^[elapsed]) (Window.init code.entry input radius)).output.length ≤ elapsed := by
  induction elapsed with
  | zero => rfl
  | succ elapsed ih =>
    rw [Function.iterate_succ_apply']
    exact (Window.step_output_bound ..).trans (Nat.succ_le_succ ih)

theorem clockedCircuit_correct {k states : Nat} (code : Code k (Fin states)) (input output : Bits)
    (clock : List Unit) (space : Nat)
    (computation : code.machine.ComputesInTimeAndSpace input output clock.length space)
    (initial advance finish : BooleanCircuit) (supplied : Bits)
    (initialValid : initial.valid = true) (layerValid : advance.valid = true) (finishValid : finish.valid = true)
    (initialConnect : initial.outputWidth = advance.inputWidth)
    (layerWidth : advance.inputWidth = advance.outputWidth)
    (finalConnect : advance.inputWidth = finish.inputWidth)
    (start : initial.eval supplied = (Window.init (k := k) code.entry input clock.length).encode)
    (step : ∀ w : Window k (Fin states) input clock.length, w.output.length < clock.length →
      advance.eval w.encode = (w.step code).encode)
    (result : ∀ w : Window k (Fin states) input clock.length,
      finish.eval w.encode = fitBits (List.replicate finish.outputWidth ()) w.output)
    (outputWidth : output.length = finish.outputWidth) :
    (clockedCircuit (initial,advance,finish,clock)).valid = true ∧
      (clockedCircuit (initial,advance,finish,clock)).eval supplied = output := by
  have repeatedValid := repeatFrom_valid initial advance clock initialValid layerValid initialConnect layerWidth
  have repeatedConnect := (repeatFrom_outputWidth initial advance clock initialConnect layerWidth).trans finalConnect
  refine ⟨valid_plug _ _ repeatedValid finishValid repeatedConnect,?_⟩
  let seed := Window.init (k := k) code.entry input clock.length
  have rounds (elapsed : Nat) (budget : elapsed ≤ clock.length) :
      ((advance.eval)^[elapsed]) (initial.eval supplied) =
        (((Window.step code)^[elapsed]) seed).encode := by
    induction elapsed with
    | zero => exact start
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le budget)]
      apply step
      exact (Window.iterate_output_bound code n).trans_lt (Nat.lt_of_succ_le budget)
  have exactOutput := Window.run_clock code input output clock.length space clock.length le_rfl computation
  change ((repeatFrom (initial,advance,clock)).plug finish).eval supplied = _
  rw [eval_plug _ _ _ repeatedValid finishValid repeatedConnect,
    eval_repeatFrom _ _ _ _ initialValid layerValid initialConnect layerWidth, rounds _ le_rfl, result, exactOutput]
  rw [fitBits, List.length_replicate, ← outputWidth]
  exact readRange output

ptime_compile clockedCircuit

end TFNP.MachineWindow
