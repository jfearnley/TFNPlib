import TFNP.Data.Circuit.ActionWireReads
import TFNP.Data.Circuit.BankWrite
import TFNP.Data.Circuit.HeadMoveCircuit
import TFNP.Data.Circuit.MachineObservationCorrect

/-! # Updating a work tape from its action wires -/

namespace TFNP.MachineWindow

open Turing BooleanCircuit

def Shape.livePorts (s : Shape) : List Unit := s.withActionPorts ++ [()]

def liveBits {s : Shape} {input : Bits} (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) : Bits :=
  w.encode ++ actionBits a ++ [false]

theorem liveBits_width {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) :
    (liveBits w a).length = s.livePorts.length := by
  simp only [liveBits,List.length_append,List.length_singleton,Window.encode_length,actionBits_length,width,
    Shape.livePorts,Shape.withActionPorts,Shape.actionPorts_length,Shape.ports_size]

theorem liveBits_readConfig {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (i : Nat) (inside : i < s.ports.length) :
    readWire (liveBits w a) i = readWire w.encode i := by
  have length : w.encode.length = s.ports.length := by rw [Window.encode_length,Shape.ports_size,width]
  unfold liveBits
  rw [List.append_assoc,readWire_append_lt _ _ _ (length.symm ▸ inside)]

theorem liveBits_readAction {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (i : Nat) (inside : i < s.withActionPorts.length) :
    readWire (liveBits w a) i = readWire (w.encode ++ actionBits a) i := by
  have length : (w.encode ++ actionBits a).length = s.withActionPorts.length := by
    simp only [List.length_append,Window.encode_length,actionBits_length,width,
      Shape.withActionPorts,Shape.actionPorts_length,Shape.ports_size]
  exact readWire_append_lt _ _ _ (length.symm ▸ inside)

def workUpdateCircuit (input : Shape × Nat) : BooleanCircuit :=
  let (s,tape) := input
  let head := s.workHeadStart tape
  let command := s.actionWorkStart tape
  let shifted := headMoveCircuit (s.livePorts,s.workHeadPorts,head,command+3,command+4)
  let present := writeBankCircuit
    (s.livePorts,s.workHeadPorts,head,s.workPresentStart tape,command,command+1)
  let data := writeBankCircuit
    (s.livePorts,s.workHeadPorts,head,s.workDataStart tape,command,command+2)
  (shifted.parallel present).parallel data

private theorem readWriteSignal (write : Option (Option Bool)) :
    readWire (writeBits write) 0 = write.isSome ∧
      readWire (writeBits write) 1 = (write.getD none).isSome ∧
      readWire (writeBits write) 2 = (write.getD none).getD false := by
  rcases write with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl⟩

theorem Window.apply_cell_at {s : Shape} {input : Bits}
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (t : Fin s.tapes.length)
    (i : Fin (2*s.clock.length+1)) :
    (w.apply a).cells t i =
      if (a.workTapes t).1.isSome && (i.val == (w.heads t).val)
      then (a.workTapes t).1.getD none else w.cells t i := by
  cases write : (a.workTapes t).1 with
  | none => simp only [Window.apply,write,Option.isSome_none,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  | some symbol =>
    by_cases same : i = w.heads t
    · subst i
      simp only [Window.apply,write,Option.isSome_some,beq_self_eq_true,Bool.and_self,
        ↓reduceIte,Option.getD_some,Function.update_self]
    · have different : (i.val == (w.heads t).val) = false := beq_eq_false_iff_ne.mpr (fun h => same (Fin.ext h))
      simp only [Window.apply,write,Option.isSome_some,different,Bool.and_false,Bool.false_eq_true,
        ↓reduceIte,Function.update_of_ne same]

theorem workUpdateCircuit_correct (s : Shape) {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (t : Fin s.tapes.length) :
    (workUpdateCircuit (s,t.val)).valid = true ∧
      (workUpdateCircuit (s,t.val)).eval (liveBits w a) =
        tapeBits ((w.apply a).heads t) ((w.apply a).cells t) := by
  let bits := liveBits w a
  let n := 2*s.clock.length+1
  let head := s.workHeadStart t.val
  let command := s.actionWorkStart t.val
  let physical := (a.workTapes t).1
  let direction := (a.workTapes t).2
  have widthBits : bits.length = s.livePorts.length := liveBits_width width w a
  have inside := t.isLt
  have pastWork := s.workData_bound t.val inside
  have lastPort := s.outputHead_bound
  have workEnd : s.workDataStart t.val+n ≤ s.ports.length := by rw [s.workWidth] at pastWork; omega
  have allHeads : head+n ≤ s.ports.length := by
    unfold Shape.workDataStart Shape.workPresentStart at workEnd
    change s.workHeadStart t.val+n ≤ _
    rw [s.workWidth] at workEnd
    omega
  have allPresent : s.workPresentStart t.val+n ≤ s.ports.length := by
    unfold Shape.workDataStart at workEnd
    rw [s.workWidth] at workEnd
    omega
  have morePorts : s.ports.length ≤ s.livePorts.length := by
    simp only [Shape.livePorts,Shape.withActionPorts,List.length_append,List.length_singleton]
    omega
  have actionBound : command+5 ≤ s.withActionPorts.length := by
    rw [← s.actionOutput_end]
    change s.actionWorkStart t.val+5 ≤ s.actionWorkStart s.tapes.length+2
    unfold Shape.actionWorkStart
    omega
  have actionFits (i : Nat) (hi : i < 5) : command+i < s.livePorts.length := by
    change command+i < (s.withActionPorts ++ [()]).length
    simp only [List.length_append,List.length_singleton]
    omega
  have configSize : w.encode.length = s.ports.length := by rw [Window.encode_length,Shape.ports_size,width]
  have commandRead (i : Nat) (hi : i < 5) :
      readWire bits (command+i) = readWire (writeBits physical ++ directionBits direction) i := by
    rw [liveBits_readAction width w a (command+i) (by omega)]
    exact readActionWork w.encode configSize a t i hi
  have headValues (i : Fin n) : readWire bits (head+i.val) = (i.val == (w.heads t).val) := by
    rw [liveBits_readConfig width w a _ (by have h := i.isLt; omega)]
    exact (w.readWorkFields width t i).1
  have presentValues (i : Fin n) : readWire bits (s.workPresentStart t.val+i.val) = (w.cells t i).isSome := by
    rw [liveBits_readConfig width w a _ (by have h := i.isLt; omega)]
    exact (w.readWorkFields width t i).2.1
  have dataValues (i : Fin n) : readWire bits (s.workDataStart t.val+i.val) = (w.cells t i).getD false := by
    rw [liveBits_readConfig width w a _ (by have h := i.isLt; omega)]
    exact (w.readWorkFields width t i).2.2
  have enable : readWire bits command = physical.isSome := by
    rw [← Nat.add_zero command,commandRead 0 (by decide),readWire_append_lt _ _ _ (by rw [writeBits_length]; decide)]
    exact (readWriteSignal physical).1
  have newPresent : readWire bits (command+1) = (physical.getD none).isSome := by
    rw [commandRead 1 (by decide),readWire_append_lt _ _ _ (by rw [writeBits_length]; decide)]
    exact (readWriteSignal physical).2.1
  have newData : readWire bits (command+2) = (physical.getD none).getD false := by
    rw [commandRead 2 (by decide),readWire_append_lt _ _ _ (by rw [writeBits_length]; decide)]
    exact (readWriteSignal physical).2.2
  have moveLeft : readWire bits (command+3) = decide ((direction.cast : Int) < 0) := by
    rw [commandRead 3 (by decide),← Nat.add_zero 3,← writeBits_length physical,readWire_append_add]
    rfl
  have moveRight : readWire bits (command+4) = decide (0 < (direction.cast : Int)) := by
    rw [commandRead 4 (by decide),show 4 = 3+1 by decide,← writeBits_length physical,readWire_append_add]
    rfl
  have projected : (wireBank s.workHeadPorts head).map (readWire bits) = oneHot n (w.heads t).val := by
    apply List.ext_getElem
    · simp [wireBank, s.workWidth,n]
    · intro i left right
      have fits : i < n := by simpa only [oneHot_length] using right
      simp only [wireBank,List.getElem_map,List.getElem_range,oneHot]
      exact headValues ⟨i,fits⟩
  have nextHead := headMoveCircuit_correct s.livePorts s.workHeadPorts head (command+3) (command+4) s.workWidth
    (by rw [s.workWidth]; exact allHeads.trans morePorts) (actionFits 3 (by decide)) (actionFits 4 (by decide))
    bits widthBits (w.heads t) direction projected moveLeft moveRight
  have nextPresent := writeBankCircuit_correct s.livePorts s.workHeadPorts head (s.workPresentStart t.val) command
    (command+1) s.workWidth bits widthBits (allHeads.trans morePorts) (allPresent.trans morePorts)
    (by simpa only [Nat.add_zero] using actionFits 0 (by decide)) (actionFits 1 (by decide))
    (fun i => i.val == (w.heads t).val) (fun i => (w.cells t i).isSome) headValues presentValues
  have nextData := writeBankCircuit_correct s.livePorts s.workHeadPorts head (s.workDataStart t.val) command
    (command+2) s.workWidth bits widthBits (allHeads.trans morePorts) (workEnd.trans morePorts)
    (by simpa only [Nat.add_zero] using actionFits 0 (by decide)) (actionFits 2 (by decide))
    (fun i => i.val == (w.heads t).val) (fun i => (w.cells t i).getD false) headValues dataValues
  let shifted := headMoveCircuit (s.livePorts,s.workHeadPorts,head,command+3,command+4)
  let present := writeBankCircuit (s.livePorts,s.workHeadPorts,head,s.workPresentStart t.val,command,command+1)
  let data := writeBankCircuit (s.livePorts,s.workHeadPorts,head,s.workDataStart t.val,command,command+2)
  have first := parallel_correct shifted present bits nextHead.1 nextPresent.1 rfl widthBits
  have all := parallel_correct (shifted.parallel present) data bits first.1 nextData.1 rfl widthBits
  refine ⟨all.1,?_⟩
  change ((shifted.parallel present).parallel data).eval bits = _
  rw [all.2,first.2,nextHead.2,nextPresent.2,nextData.2,enable,newPresent,newData]
  have cells_present :
      (List.ofFn fun i => if physical.isSome && (i.val == (w.heads t).val)
        then (physical.getD none).isSome else (w.cells t i).isSome) =
        List.ofFn (fun i => ((w.apply a).cells t i).isSome) := by
    apply congrArg List.ofFn
    funext i
    rw [Window.apply_cell_at]
    split <;> rfl
  have cells_data :
      (List.ofFn fun i => if physical.isSome && (i.val == (w.heads t).val)
        then (physical.getD none).getD false else (w.cells t i).getD false) =
        List.ofFn (fun i => ((w.apply a).cells t i).getD false) := by
    apply congrArg List.ofFn
    funext i
    rw [Window.apply_cell_at]
    split <;> rfl
  rw [cells_present,cells_data]
  rfl

ptime_compile workUpdateCircuit

end TFNP.MachineWindow
