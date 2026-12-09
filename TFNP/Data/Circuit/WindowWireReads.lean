import TFNP.Data.Circuit.MachineOffsets

/-! # Reading the individual banks in a window encoding -/

namespace TFNP.MachineWindow

open BooleanCircuit

private theorem read_part (before part after : Bits) (i : Nat) (inside : i < part.length) :
    readWire (before ++ part ++ after) (before.length+i) = readWire part i := by
  rw [List.append_assoc,readWire_append_add,readWire_append_lt _ _ _ inside]

theorem Window.readInput {s : Shape} {input : Bits}
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (i : Fin input.length) : readWire w.encode i.val = readWire input i.val := by
  simp only [Window.encode,List.append_assoc]
  exact readWire_append_lt _ _ _ i.isLt

theorem Window.readState {s : Shape} {input : Bits}
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (width : input.length = s.input.length) (i : Fin (s.states.length+1)) :
    readWire w.encode (s.stateStart+i.val) = readWire (stateBits w.state) i.val := by
  have offset : input.length = s.stateStart := width
  have inside : i.val < (stateBits w.state).length := by
    simpa only [stateBits,oneHot_length] using i.isLt
  rw [← offset,Window.encode]
  simp only [List.append_assoc]
  rw [← List.append_assoc input (stateBits w.state)]
  exact read_part _ _ _ _ inside

theorem Window.readInputHead {s : Shape} {input : Bits}
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (width : input.length = s.input.length) (i : Fin (input.length+2)) :
    readWire w.encode (s.inputHeadStart+i.val) = (i.val == w.inputPos.val) := by
  let before := input ++ stateBits w.state
  have offset : before.length = s.inputHeadStart := by
    simp only [before,Shape.inputHeadStart,Shape.stateStart,stateBits,Shape.stateWidth,
      List.length_append,oneHot_length,width]
  have inside : i.val < (oneHot (input.length+2) w.inputPos.val).length := by
    simpa only [oneHot_length] using i.isLt
  rw [← offset,Window.encode]
  change readWire (before ++ oneHot (input.length+2) w.inputPos.val ++ _ ++ _ ++ _) _ = _
  simp only [List.append_assoc]
  rw [← List.append_assoc before (oneHot (input.length+2) w.inputPos.val)]
  rw [read_part _ _ _ _ inside, readWire_oneHot i.isLt]

private theorem flatMap_size {α : Type} (xs : List α) (f : α → Bits) (n : Nat)
    (sizes : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,sizes,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem Window.readWorkTape {s : Shape} {input : Bits}
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (width : input.length = s.input.length) (tape : Fin s.tapes.length) (i : Nat)
    (inTape : i < 3*s.workHeadPorts.length) :
    readWire w.encode (s.workHeadStart tape.val+i) =
      readWire (tapeBits (w.heads tape) (w.cells tape)) i := by
  let row := fun t => tapeBits (w.heads t) (w.cells t)
  let tapes := List.finRange s.tapes.length
  have under : tape.val < tapes.length := by simpa only [tapes,List.length_finRange] using tape.isLt
  let pre := (tapes.take tape.val).flatMap row
  let post := (tapes.drop (tape.val+1)).flatMap row
  let front := input ++ stateBits w.state ++ oneHot (input.length+2) w.inputPos.val
  let before := front ++ pre
  have rowSizes (t : Fin s.tapes.length) : (row t).length = 3*s.workHeadPorts.length := by
    change (tapeBits (w.heads t) (w.cells t)).length = _
    rw [tapeBits_length,Shape.workWidth]
  have region : tapes.flatMap row = pre ++ row tape ++ post := by
    have divided : tapes.take tape.val ++ tapes[tape.val] :: tapes.drop (tape.val+1) = tapes := by
      rw [← List.drop_eq_getElem_cons under,List.take_append_drop]
    have selected : tapes[tape.val] = tape := by simp [tapes]
    simpa only [pre,post,List.flatMap_append,List.flatMap_cons,selected,List.append_assoc]
      using (congrArg (List.flatMap row) divided).symm
  have offset : before.length = s.workHeadStart tape.val := by
    simp only [before,front,pre,Shape.workHeadStart,Shape.inputHeadStart,Shape.stateStart,Shape.stateWidth,
      Shape.inputsWidth,stateBits,oneHot_length,List.length_append,width,
      flatMap_size _ _ _ rowSizes,List.length_take,tapes,List.length_finRange,Nat.min_eq_left tape.isLt.le]
    rw [Nat.mul_comm tape.val]
  have encode_eq : w.encode = before ++ row tape ++
      (post ++ oneHot (s.clock.length+1) w.output.length ++ fitBits (List.replicate s.clock.length ()) w.output) := by
    change front ++ tapes.flatMap row ++ oneHot (s.clock.length+1) w.output.length ++
      fitBits (List.replicate s.clock.length ()) w.output = _
    rw [region]
    simp only [before,List.append_assoc]
  rw [encode_eq,← offset]
  have inside : i < (row tape).length := by rwa [rowSizes]
  exact read_part _ _ _ _ inside

end TFNP.MachineWindow
