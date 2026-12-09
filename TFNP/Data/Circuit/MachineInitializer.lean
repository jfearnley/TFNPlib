import TFNP.Data.Circuit.MachineOffsets

/-! # Initial and output circuits for a clocked machine -/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

def initialSuffix (s : Shape) (entry : Nat) : Bits :=
  oneHotFor (s.statePorts,entry+1) ++ oneHotFor (s.inputHeadPorts,1) ++
    (s.tapes.flatMap fun _ =>
      oneHotFor (s.workHeadPorts,s.clock.length) ++
        s.workHeadPorts.map (fun _ => false) ++ s.workHeadPorts.map (fun _ => false)) ++
    oneHotFor (s.outputHeadPorts,0) ++ s.clock.map (fun _ => false)

def initialCircuit (input : Shape × Nat) : BooleanCircuit :=
  let (shape,entry) := input
  (identityFor shape.input).parallel (constantFor shape.input (initialSuffix shape entry))

private theorem ofFn_false (n : Nat) : List.ofFn (fun _ : Fin n => false) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ,List.replicate_succ,ih]

private theorem flatMap_replicate {α β : Type} (rows : List α) (block : List β) :
    rows.flatMap (fun _ => block) = (List.replicate rows.length block).flatten := by
  induction rows with
  | nil => rfl
  | cons head rest ih => rw [List.flatMap_cons,List.length_cons,List.replicate_succ,List.flatten_cons,ih]

private theorem fillFalse {α : Type} (axes : List α) : axes.map (fun _ => false) = List.replicate axes.length false := by
  exact @List.map_const α Bool axes false

theorem initialCircuit_correct (s : Shape) (entry : Fin s.states.length) (input : Bits)
    (width : input.length = s.input.length) :
    (initialCircuit (s,entry.val)).valid = true ∧
      (initialCircuit (s,entry.val)).eval input =
        (Window.init (k := s.tapes.length) entry input s.clock.length).encode := by
  let tail := initialSuffix s entry.val
  have out := parallel_correct (identityFor s.input) (constantFor s.input tail) input
    (identityFor_valid _) (constantFor_valid _ _) rfl width
  refine ⟨out.1,?_⟩
  change ((identityFor s.input).parallel (constantFor s.input tail)).eval input = _
  rw [out.2,identityFor_eval _ _ width,constantFor_eval]
  simp only [tail,initialSuffix,oneHotFor,oneHot,Shape.stateWidth,Shape.inputsWidth,Shape.workWidth,Shape.outputHeadWidth,
    Window.encode,Window.init,stateBits,Option.elim_some,Fin.val_one, List.length_nil,tapeBits,Option.isSome_none,
    Option.getD_none,ofFn_false,fillFalse,width]
  have desired : fitBits (List.replicate s.clock.length ()) [] = List.replicate s.clock.length false := by
    simp only [fitBits,List.length_replicate,List.getElem?_nil,Option.getD_none]
    rw [fillFalse,List.length_range]
  rw [desired]
  simp only [flatMap_replicate,List.length_finRange,List.append_assoc]

ptime_compile initialCircuit

end TFNP.MachineWindow
