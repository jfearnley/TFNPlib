import TFNP.Data.Circuit.MachineOffsets

/-! # Project a fixed-width output from a machine configuration -/

namespace TFNP.MachineWindow

open PTime.TM.Runtime BooleanCircuit

def outputCircuit (input : Shape × List Unit) : BooleanCircuit :=
  let (s,outputWidth) := input
  wireProjection (s.ports,wireBank outputWidth s.outputDataStart)

theorem outputCircuit_correct (s : Shape) (outputWidth : List Unit)
    (fits : outputWidth.length ≤ s.clock.length) {input : Bits}
    (inputWidth : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) :
    (outputCircuit (s,outputWidth)).valid = true ∧
      (outputCircuit (s,outputWidth)).eval w.encode = fitBits outputWidth w.output := by
  have width : w.encode.length = s.ports.length := by
    rw [Window.encode_length, Shape.ports_size, inputWidth]
  have ready (pin : Nat) (present : pin ∈ wireBank outputWidth s.outputDataStart) :
      pin < s.ports.length := by
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp present
    rw [← s.output_start_bound]
    exact Nat.add_lt_add_left ((List.mem_range.mp inside).trans_le fits) _
  let before :=
    input ++ stateBits w.state ++ oneHot (input.length+2) w.inputPos.val ++
      ((List.finRange s.tapes.length).flatMap fun t => tapeBits (w.heads t) (w.cells t)) ++
      oneHot (s.clock.length+1) w.output.length
  have split : w.encode = before ++ fitBits s.clock w.output := by
    have units : List.replicate s.clock.length () = s.clock := by
      induction s.clock with
      | nil => rfl
      | cons a as ih =>
        cases a
        simp only [List.length_cons,List.replicate_succ,ih]
    rw [Window.encode,units]
  have address : before.length = s.outputDataStart := by
    have sum := congrArg List.length split
    rw [width,List.length_append,fitBits_length,← s.output_start_bound] at sum
    omega
  refine ⟨wireProjection_valid _ _ ready,?_⟩
  rw [outputCircuit,wireProjection_eval _ _ _ width,split,← address]
  simp only [wireBank,List.map_map,Function.comp_def,readWire_append_add]
  apply List.ext_getElem
  · simp [fitBits]
  · intro i left right
    have hi : i < outputWidth.length := by simpa only [fitBits_length] using right
    have place : i < (fitBits s.clock w.output).length := by rw [fitBits_length]; exact hi.trans_le fits
    simp only [List.getElem_map,List.getElem_range]
    rw [readWire,List.getElem?_eq_getElem place,Option.getD_some]
    simp only [fitBits,List.getElem_map,List.getElem_range]

ptime_compile outputCircuit

end TFNP.MachineWindow
