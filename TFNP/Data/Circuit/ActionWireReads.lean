import TFNP.Data.Circuit.MachineOffsets

/-! # Fixed positions of state, movement, and write signals in machine actions -/

namespace TFNP.MachineWindow

open Turing BooleanCircuit

def Shape.actionPorts (s : Shape) : List Unit :=
  s.statePorts ++ [(),()] ++ (s.tapes.flatMap fun _ => [(),(),(),(),()]) ++ [(),()]

def Shape.withActionPorts (s : Shape) : List Unit := s.ports ++ s.actionPorts

def Shape.actionStateStart (s : Shape) : Nat := s.ports.length
def Shape.actionInputStart (s : Shape) : Nat := s.actionStateStart+s.statePorts.length
def Shape.actionWorkStart (s : Shape) (t : Nat) : Nat := s.actionInputStart+2+5*t
def Shape.actionOutputStart (s : Shape) : Nat := s.actionWorkStart s.tapes.length

private theorem uniformBlocks {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (length : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,length,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem Shape.actionPorts_length (s : Shape) :
    s.actionPorts.length = s.states.length+1+2+5*s.tapes.length+2 := by
  have work : (s.tapes.flatMap (fun _ => [(),(),(),(),()])).length = s.tapes.length*5 :=
    uniformBlocks s.tapes (fun _ => [(),(),(),(),()]) 5 (fun _ => rfl)
  simp only [Shape.actionPorts,List.length_append,Shape.stateWidth,work,List.length_cons,List.length_nil]
  omega

theorem Shape.actionOutput_end (s : Shape) :
    s.actionOutputStart+2 = s.withActionPorts.length := by
  simp only [Shape.actionOutputStart,Shape.actionWorkStart,Shape.actionInputStart,Shape.actionStateStart,
    Shape.withActionPorts,List.length_append,Shape.actionPorts_length,Shape.stateWidth]
  omega

theorem writeBits_length (write : Option (Option Bool)) : (writeBits write).length = 3 := by
  rcases write with _ | (_ | _) <;> rfl

private theorem local_read (before part after : Bits) (i : Nat) (fits : i < part.length) :
    readWire (before ++ part ++ after) (before.length+i) = readWire part i := by
  rw [List.append_assoc,readWire_append_add,readWire_append_lt _ _ _ fits]

theorem readActionState {s : Shape} (saved : Bits) (width : saved.length = s.ports.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (i : Nat) (inside : i < s.statePorts.length) :
    readWire (saved ++ actionBits a) (s.actionStateStart+i) = readWire (stateBits a.state) i := by
  have size : (stateBits a.state).length = s.statePorts.length := by simp [stateBits,Shape.stateWidth]
  rw [Shape.actionStateStart,← width,actionBits]
  simp only [List.append_assoc]
  rw [← List.append_assoc saved (stateBits a.state)]
  exact local_read _ _ _ _ (size.symm ▸ inside)

theorem readActionInput {s : Shape} (saved : Bits) (width : saved.length = s.ports.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (i : Nat) (inside : i < 2) :
    readWire (saved ++ actionBits a) (s.actionInputStart+i) = readWire (directionBits a.inputTape) i := by
  let before := saved ++ stateBits a.state
  have size : before.length = s.actionInputStart := by
    simp [before,width,stateBits,Shape.actionInputStart,Shape.actionStateStart,Shape.stateWidth]
  rw [← size,actionBits]
  simp only [List.append_assoc]
  rw [← List.append_assoc saved (stateBits a.state)]
  change readWire (before ++ (directionBits a.inputTape ++ _)) _ = _
  rw [← List.append_assoc before (directionBits a.inputTape)]
  exact local_read _ _ _ _ inside

theorem readActionWork {s : Shape} (saved : Bits) (width : saved.length = s.ports.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (t : Fin s.tapes.length) (i : Nat) (inside : i < 5) :
    readWire (saved ++ actionBits a) (s.actionWorkStart t.val+i) =
      readWire (writeBits (a.workTapes t).1 ++ directionBits (a.workTapes t).2) i := by
  let tapes := List.finRange s.tapes.length
  let row := fun j => writeBits (a.workTapes j).1 ++ directionBits (a.workTapes j).2
  let prior := (tapes.take t.val).flatMap row
  let after := (tapes.drop (t.val+1)).flatMap row
  let before := saved ++ stateBits a.state ++ directionBits a.inputTape ++ prior
  have sizes (j : Fin s.tapes.length) : (row j).length = 5 := by
    simp only [row,List.length_append,writeBits_length,directionBits,List.length_cons,List.length_nil]
  have h : t.val < tapes.length := by simpa only [tapes,List.length_finRange] using t.isLt
  have divided : tapes.take t.val ++ tapes[t.val] :: tapes.drop (t.val+1) = tapes := by
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  have atTape : tapes[t.val] = t := by simp [tapes]
  have parts : tapes.flatMap row = prior ++ row t ++ after := by
    simpa only [prior,after,List.flatMap_append,List.flatMap_cons,atTape,List.append_assoc]
      using (congrArg (List.flatMap row) divided).symm
  have address : before.length = s.actionWorkStart t.val := by
    simp only [before,List.length_append,width,Shape.actionWorkStart,Shape.actionInputStart,Shape.actionStateStart,
      Shape.stateWidth,stateBits,oneHot_length,directionBits,List.length_cons,List.length_nil,prior,
      uniformBlocks _ _ _ sizes,List.length_take,tapes,List.length_finRange,Nat.min_eq_left t.isLt.le]
    rw [Nat.mul_comm t.val]
  have action_eq : saved ++ actionBits a = before ++ row t ++ (after ++ symbolBits a.output) := by
    change saved ++ (stateBits a.state ++ directionBits a.inputTape ++ tapes.flatMap row ++ symbolBits a.output) = _
    rw [parts]
    simp only [before,List.append_assoc]
  rw [action_eq,← address]
  exact local_read _ _ _ _ (by rwa [sizes])

theorem readActionOutput {s : Shape} (saved : Bits) (width : saved.length = s.ports.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (i : Nat) :
    readWire (saved ++ actionBits a) (s.actionOutputStart+i) = readWire (symbolBits a.output) i := by
  let before := saved ++ stateBits a.state ++ directionBits a.inputTape ++
    ((List.finRange s.tapes.length).flatMap fun j => writeBits (a.workTapes j).1 ++ directionBits (a.workTapes j).2)
  have parts : saved ++ actionBits a = before ++ symbolBits a.output := by
    simp only [before,actionBits,List.append_assoc]
  have address : before.length = s.actionOutputStart := by
    have writeLength (j : Fin s.tapes.length) :
        (writeBits (a.workTapes j).1 ++ directionBits (a.workTapes j).2).length = 5 := by
      simp only [List.length_append,writeBits_length,directionBits,List.length_cons,List.length_nil]
    have work : ((List.finRange s.tapes.length).flatMap fun j =>
        writeBits (a.workTapes j).1 ++ directionBits (a.workTapes j).2).length = s.tapes.length*5 := by
      rw [uniformBlocks _ _ _ writeLength,List.length_finRange]
    dsimp only [before]
    rw [List.length_append,work]
    simp only [List.length_append,width,stateBits,oneHot_length,directionBits,List.length_cons,List.length_nil,
      Shape.actionOutputStart,Shape.actionWorkStart,
      Shape.actionInputStart,Shape.actionStateStart,Shape.stateWidth]
    rw [Nat.mul_comm s.tapes.length]
  rw [parts,← address,readWire_append_add]

end TFNP.MachineWindow
