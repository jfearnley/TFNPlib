import TFNP.Data.Circuit.MachineOutputUpdate
import TFNP.Data.Circuit.ParallelDirect

/-! # Updating all banks of an encoded machine window -/

namespace TFNP.MachineWindow

open Turing BooleanCircuit

def unchangedInputCircuit (s : Shape) : BooleanCircuit :=
  wireProjection (s.livePorts,List.range s.input.length)

def nextStateCircuit (s : Shape) : BooleanCircuit :=
  wireProjection (s.livePorts,wireBank s.statePorts s.actionStateStart)

def inputHeadUpdateCircuit (s : Shape) : BooleanCircuit :=
  headMoveCircuit (s.livePorts,s.inputHeadPorts,s.inputHeadStart,s.actionInputStart,s.actionInputStart+1)

def updateParts (s : Shape) : List BooleanCircuit :=
  [unchangedInputCircuit s,nextStateCircuit s,inputHeadUpdateCircuit s] ++
    (List.range s.tapes.length).map (fun i => workUpdateCircuit (s,i)) ++ [outputUpdateCircuit s]

def windowUpdateCircuit (s : Shape) : BooleanCircuit :=
  parallelDirect (s.livePorts,updateParts s)

private theorem layoutFits (s : Shape) :
    s.ports.length ≤ s.livePorts.length ∧ s.withActionPorts.length ≤ s.livePorts.length := by
  simp only [Shape.livePorts,Shape.withActionPorts,List.length_append,List.length_singleton]
  omega

private theorem inputPortFits (s : Shape) : s.input.length ≤ s.ports.length :=
  s.output_start_bound.symm ▸ (by
    unfold Shape.outputDataStart Shape.outputHeadStart Shape.workHeadStart Shape.inputHeadStart Shape.stateStart
    omega)

theorem unchangedInputCircuit_correct (s : Shape) {bits : Bits}
    (width : bits.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) bits s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) :
    (unchangedInputCircuit s).valid = true ∧
      (unchangedInputCircuit s).eval (liveBits w a) = bits := by
  have bounded (i : Nat) (h : i ∈ List.range s.input.length) :
      i < s.livePorts.length :=
    (List.mem_range.mp h).trans_le ((inputPortFits s).trans (layoutFits s).1)
  refine ⟨wireProjection_valid _ _ bounded, ?_⟩
  rw [unchangedInputCircuit,wireProjection_eval _ _ _ (liveBits_width width w a),← width]
  calc
    (List.range bits.length).map (readWire (liveBits w a)) =
        (List.range bits.length).map (readWire bits) := by
      apply List.map_congr_left
      intro i hi
      have inside := List.mem_range.mp hi
      have portFits : i < s.ports.length := (show i < s.input.length from width ▸ inside).trans_le (inputPortFits s)
      rw [liveBits_readConfig width w a i portFits]
      exact w.readInput ⟨i,inside⟩
    _ = bits := readRange _

theorem nextStateCircuit_correct (s : Shape) {bits : Bits}
    (width : bits.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) bits s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) :
    (nextStateCircuit s).valid = true ∧
      (nextStateCircuit s).eval (liveBits w a) = stateBits a.state := by
  have stateFits : s.actionStateStart+s.statePorts.length ≤ s.withActionPorts.length := by
    rw [← s.actionOutput_end]
    unfold Shape.actionOutputStart Shape.actionWorkStart Shape.actionInputStart
    omega
  have bounded (i : Nat) (h : i ∈ wireBank s.statePorts s.actionStateStart) :
      i < s.livePorts.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (Nat.add_lt_add_left (List.mem_range.mp hj) _).trans_le (stateFits.trans (layoutFits s).2)
  refine ⟨wireProjection_valid _ _ bounded,?_⟩
  rw [nextStateCircuit,wireProjection_eval _ _ _ (liveBits_width width w a)]
  apply List.ext_getElem
  · simp [wireBank,Shape.stateWidth,stateBits]
  · intro i readReady stateReady
    have position : i < s.statePorts.length := by simpa only [stateBits,oneHot_length,Shape.stateWidth] using stateReady
    have address : s.actionStateStart+i < s.withActionPorts.length :=
      (Nat.add_lt_add_left position _).trans_le stateFits
    have baseWidth : w.encode.length = s.ports.length := by
      rw [Window.encode_length,Shape.ports_size,width]
    simp only [wireBank,List.getElem_map,List.getElem_range]
    rw [liveBits_readAction width w a _ address,readActionState w.encode baseWidth a i position,
      readWire,List.getElem?_eq_getElem stateReady,Option.getD_some]

theorem inputHeadUpdateCircuit_correct (s : Shape) {bits : Bits}
    (width : bits.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) bits s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) :
    (inputHeadUpdateCircuit s).valid = true ∧
      (inputHeadUpdateCircuit s).eval (liveBits w a) =
        oneHot (bits.length+2) (w.apply a).inputPos.val := by
  have inputFits : s.inputHeadStart+s.inputHeadPorts.length ≤ s.ports.length := by
    have room := s.outputHead_bound
    unfold Shape.outputHeadStart Shape.workHeadStart at room
    omega
  have actionFits : s.actionInputStart+2 ≤ s.withActionPorts.length := by
    rw [← s.actionOutput_end]
    unfold Shape.actionOutputStart Shape.actionWorkStart
    omega
  have size : s.inputHeadPorts.length = bits.length+2 := by rw [s.inputsWidth,width]
  have heads : (wireBank s.inputHeadPorts s.inputHeadStart).map (readWire (liveBits w a)) =
      oneHot (bits.length+2) w.inputPos.val := by
    apply List.ext_getElem
    · simp only [wireBank,List.length_map,List.length_range,oneHot_length,size]
    · intro i lhs rhs
      have position : i < bits.length+2 := by simpa only [oneHot_length] using rhs
      have b : i < s.inputHeadPorts.length := size.symm ▸ position
      simp only [wireBank,List.getElem_map,List.getElem_range,oneHot]
      rw [liveBits_readConfig width w a _ ((Nat.add_lt_add_left b _).trans_le inputFits)]
      exact w.readInputHead width ⟨i,position⟩
  have baseWidth : w.encode.length = s.ports.length := by
    rw [Window.encode_length,Shape.ports_size,width]
  have direction (i : Nat) (hi : i < 2) :
      readWire (liveBits w a) (s.actionInputStart+i) = readWire (directionBits a.inputTape) i := by
    rw [liveBits_readAction width w a _ (by omega),readActionInput w.encode baseWidth a i hi]
  have leftBit : readWire (liveBits w a) s.actionInputStart = decide ((a.inputTape.cast : Int) < 0) := by
    rw [← Nat.add_zero s.actionInputStart,direction 0 (by decide)]
    rfl
  have rightBit : readWire (liveBits w a) (s.actionInputStart+1) = decide (0 < (a.inputTape.cast : Int)) := by
    rw [direction 1 (by decide)]
    rfl
  have checked := headMoveCircuit_correct s.livePorts s.inputHeadPorts s.inputHeadStart s.actionInputStart
    (s.actionInputStart+1) size (inputFits.trans (layoutFits s).1)
    (show s.actionInputStart < s.withActionPorts.length by omega |>.trans_le (layoutFits s).2)
    (show s.actionInputStart+1 < s.withActionPorts.length by omega |>.trans_le (layoutFits s).2)
    (liveBits w a) (liveBits_width width w a) w.inputPos a.inputTape heads leftBit rightBit
  refine ⟨checked.1,checked.2.trans ?_⟩
  simp only [Window.apply,moveInputPos_eq_slideHead]

theorem windowUpdateCircuit_correct (s : Shape) {bits : Bits} (width : bits.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) bits s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (room : w.output.length < s.clock.length) :
    (windowUpdateCircuit s).valid = true ∧
      (windowUpdateCircuit s).eval (liveBits w a) = (w.apply a).encode := by
  have input := unchangedInputCircuit_correct s width w a
  have state := nextStateCircuit_correct s width w a
  have inputHead := inputHeadUpdateCircuit_correct s width w a
  have output := outputUpdateCircuit_correct s width w a room
  have parts (c : BooleanCircuit) (h : c ∈ updateParts s) : c.valid = true ∧ c.inputWidth = s.livePorts.length := by
    simp only [updateParts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at h
    rcases h with ⟨⟨rfl | rfl | rfl⟩ | ⟨i,inside,rfl⟩⟩ | rfl
    · exact ⟨input.1,rfl⟩
    · exact ⟨state.1,rfl⟩
    · exact ⟨inputHead.1,rfl⟩
    · exact ⟨(workUpdateCircuit_correct s width w a ⟨i,inside⟩).1,rfl⟩
    · exact ⟨output.1,rfl⟩
  have both := parallelDirect_correct s.livePorts (updateParts s) (liveBits w a) (liveBits_width width w a) parts
  refine ⟨both.1,both.2.2.trans ?_⟩
  have range : List.range s.tapes.length = (List.finRange s.tapes.length).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i left right
      simp only [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  have tapes (i : Fin s.tapes.length) :
      (workUpdateCircuit (s,i.val)).eval (liveBits w a) =
        tapeBits ((w.apply a).heads i) ((w.apply a).cells i) := (workUpdateCircuit_correct s width w a i).2
  simp only [updateParts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,
    input.2,state.2,inputHead.2,output.2,List.flatMap_map,range,tapes,
    Window.encode,Window.apply,List.append_assoc]
  have axes : List.replicate s.clock.length () = s.clock := by
    induction s.clock with
    | nil => rfl
    | cons tick tail ih => cases tick; simp only [List.length_cons,List.replicate_succ,ih]
  rw [axes,List.append_nil]

ptime_compile windowUpdateCircuit

end TFNP.MachineWindow
