import TFNP.Data.Circuit.MachineWorkUpdate

/-! # Moving the output head and writing its next bit -/

namespace TFNP.MachineWindow

open Turing BooleanCircuit

def outputUpdateCircuit (s : Shape) : BooleanCircuit :=
  let shifted := headMoveCircuit
    (s.livePorts,s.outputHeadPorts,s.outputHeadStart,s.withActionPorts.length,s.actionOutputStart)
  let written := writeBankCircuit
    (s.livePorts,s.clock,s.outputHeadStart,s.outputDataStart,s.actionOutputStart,s.actionOutputStart+1)
  shifted.parallel written

private theorem output_split {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) :
    ∃ before : Bits, before.length = s.outputHeadStart ∧
      w.encode = before ++ oneHot (s.clock.length+1) w.output.length ++ fitBits s.clock w.output := by
  let before := input ++ stateBits w.state ++ oneHot (input.length+2) w.inputPos.val ++
    ((List.finRange s.tapes.length).flatMap fun t => tapeBits (w.heads t) (w.cells t))
  have ticks : List.replicate s.clock.length () = s.clock := by
    induction s.clock with
    | nil => rfl
    | cons a tail ih => cases a; simp only [List.length_cons,List.replicate_succ,ih]
  have split : w.encode = before ++ oneHot (s.clock.length+1) w.output.length ++ fitBits s.clock w.output := by
    rw [Window.encode,ticks]
  have lengths := congrArg List.length split
  rw [Window.encode_length,width,← s.ports_size,List.length_append,List.length_append,
    oneHot_length,fitBits_length,← s.output_start_bound,Shape.outputDataStart,Shape.outputHeadWidth] at lengths
  exact ⟨before,by omega,split⟩

theorem Window.readOutputHead {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (i : Fin (s.clock.length+1)) :
    readWire w.encode (s.outputHeadStart+i.val) = (i.val == w.output.length) := by
  obtain ⟨before,base,split⟩ := output_split width w
  have inside : i.val < (oneHot (s.clock.length+1) w.output.length).length := by
    simpa only [oneHot_length] using i.isLt
  rw [split,← base,List.append_assoc,readWire_append_add,readWire_append_lt _ _ _ inside]
  exact readWire_oneHot i.isLt

theorem Window.readOutputData {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) (i : Fin s.clock.length) :
    readWire w.encode (s.outputDataStart+i.val) = readWire w.output i.val := by
  obtain ⟨before,base,split⟩ := output_split width w
  have address : (before ++ oneHot (s.clock.length+1) w.output.length).length = s.outputDataStart := by
    rw [List.length_append,base,oneHot_length,Shape.outputDataStart,Shape.outputHeadWidth]
  rw [split,← address,readWire_append_add]
  have inside : i.val < (fitBits s.clock w.output).length := by rw [fitBits_length]; exact i.isLt
  rw [readWire,List.getElem?_eq_getElem inside,Option.getD_some]
  simp only [fitBits,List.getElem_map,List.getElem_range,readWire]

private theorem read_appendBit (xs : Bits) (bit : Bool) (i : Nat) :
    readWire (xs ++ [bit]) i =
      if i == xs.length then bit else readWire xs i := by
  by_cases same : i = xs.length
  · subst i
    rw [beq_self_eq_true,ite_eq_left rfl,← Nat.add_zero xs.length,readWire_append_add]
    rfl
  · have different := beq_eq_false_iff_ne.mpr same
    rw [different,ite_eq_right Bool.false_ne_true]
    by_cases inside : i < xs.length
    · exact readWire_append_lt _ _ _ inside
    · unfold readWire
      have later : xs.length < i := by omega
      rw [List.getElem?_append_right later.le]
      have left : [bit][i-xs.length]? = none := List.getElem?_eq_none (by simp; omega)
      have right : xs[i]? = none := List.getElem?_eq_none later.le
      rw [left,right]

theorem outputUpdateCircuit_correct (s : Shape) {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (a : Action s.tapes.length Bool (Fin s.states.length)) (room : w.output.length < s.clock.length) :
    (outputUpdateCircuit s).valid = true ∧
      (outputUpdateCircuit s).eval (liveBits w a) =
        oneHot (s.clock.length+1) (w.apply a).output.length ++ fitBits s.clock (w.apply a).output := by
  let bits := liveBits w a
  let cursor : Fin (s.clock.length+1) := ⟨w.output.length,by omega⟩
  let move := if a.output.isSome then SignType.pos else 0
  let start := s.outputHeadStart
  let enable := s.actionOutputStart
  let keepFalse := s.withActionPorts.length
  have fits : bits.length = s.livePorts.length := liveBits_width width w a
  have headEnd := s.outputHead_bound
  have dataEnd := s.output_start_bound
  have actionEnd := s.actionOutput_end
  have liveEnd : s.livePorts.length = keepFalse+1 := List.length_append.trans rfl
  have morePorts : s.ports.length ≤ s.livePorts.length := by
    simp only [Shape.livePorts,Shape.withActionPorts,List.length_append,List.length_singleton]
    omega
  have baseWidth : w.encode.length = s.ports.length := by rw [Window.encode_length,Shape.ports_size,width]
  have readCfgHead (i : Fin (s.clock.length+1)) :
      readWire bits (start+i.val) = (i.val == cursor.val) := by
    have within := i.isLt
    rw [s.outputHeadWidth] at headEnd
    rw [liveBits_readConfig width w a _ (by change s.outputHeadStart+i.val < _; omega)]
    exact w.readOutputHead width i
  have readCfgData (i : Fin s.clock.length) :
      readWire bits (s.outputDataStart+i.val) = readWire w.output i.val := by
    have within := i.isLt
    rw [liveBits_readConfig width w a _ (by omega)]
    exact w.readOutputData width i
  have readEnable : readWire bits enable = a.output.isSome := by
    rw [liveBits_readAction width w a _ (by change s.actionOutputStart < _; omega),← Nat.add_zero enable,
      readActionOutput w.encode baseWidth a 0]
    cases a.output <;> rfl
  have readValue : readWire bits (enable+1) = a.output.getD false := by
    rw [liveBits_readAction width w a _ (by change s.actionOutputStart+1 < _; omega),
      readActionOutput w.encode baseWidth a 1]
    cases a.output <;> rfl
  have readFalse : readWire bits keepFalse = false := by
    have count : (w.encode ++ actionBits a).length = keepFalse := by
      simp only [List.length_append,baseWidth,actionBits_length,keepFalse,Shape.withActionPorts,Shape.actionPorts_length]
    rw [← count,← Nat.add_zero (w.encode++actionBits a).length]
    change readWire ((w.encode++actionBits a)++[false]) _ = _
    rw [readWire_append_add]
    rfl
  have readLeft : readWire bits keepFalse = decide ((move.cast : Int) < 0) := by
    rw [readFalse]
    unfold move
    cases a.output <;> rfl
  have readRight : readWire bits enable = decide (0 < (move.cast : Int)) := by
    rw [readEnable]
    unfold move
    cases a.output <;> rfl
  have headBits : (wireBank s.outputHeadPorts start).map (readWire bits) = oneHot (s.clock.length+1) cursor.val := by
    apply List.ext_getElem
    · simp [wireBank,s.outputHeadWidth]
    · intro i lhs rhs
      have inside : i < s.clock.length+1 := by simpa only [oneHot_length] using rhs
      simp only [wireBank,List.getElem_map,List.getElem_range,oneHot]
      exact readCfgHead ⟨i,inside⟩
  have updatedHead := headMoveCircuit_correct s.livePorts s.outputHeadPorts start keepFalse enable s.outputHeadWidth
    (headEnd.trans morePorts) (by rw [liveEnd]; omega)
    (by rw [liveEnd]; change s.actionOutputStart < s.withActionPorts.length+1; omega)
    bits fits cursor move headBits readLeft readRight
  have writeHead (i : Fin s.clock.length) : readWire bits (start+i.val) = (i.val == w.output.length) :=
    readCfgHead i.castSucc
  have updatedData := writeBankCircuit_correct s.livePorts s.clock start s.outputDataStart enable (enable+1) rfl
    bits fits (by rw [s.outputHeadWidth] at headEnd; change s.outputHeadStart+s.clock.length ≤ _; omega)
    (dataEnd.le.trans morePorts) (by rw [liveEnd]; change s.actionOutputStart < s.withActionPorts.length+1; omega)
    (by rw [liveEnd]; change s.actionOutputStart+1 < s.withActionPorts.length+1; omega)
    (fun i => i.val == w.output.length) (fun i => readWire w.output i.val) writeHead readCfgData
  have both := parallel_correct _ _ bits updatedHead.1 updatedData.1 rfl fits
  refine ⟨both.1,?_⟩
  rw [outputUpdateCircuit,both.2,updatedHead.2,updatedData.2,readEnable,readValue]
  have moveEq : (slideHead cursor move).val = (w.apply a).output.length := by
    cases emits : a.output
    · have below : w.output.length ≤ s.clock.length := room.le
      simp only [Window.apply,emits,Option.toList_none,List.append_nil,move,Option.isSome_none,
        Bool.false_eq_true,↓reduceIte,slideHead,SignType.cast,Int.add_zero,Int.toNat_natCast,cursor,Nat.min_eq_right below]
    · have below : w.output.length+1 ≤ s.clock.length := room
      simp only [Window.apply,emits,Option.toList_some,List.length_append,List.length_singleton,move,Option.isSome_some,
        ↓reduceIte,slideHead,SignType.cast,cursor]
      rw [show ((w.output.length : Int)+1).toNat = w.output.length+1 by omega,Nat.min_eq_right below]
  rw [moveEq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i lhs rhs
    simp only [List.getElem_ofFn,fitBits,List.getElem_map,List.getElem_range,Window.apply]
    cases emits : a.output with
    | none => simp only [Option.isSome_none,Bool.false_and,Bool.false_eq_true,↓reduceIte,
        Option.toList_none,List.append_nil,readWire]
    | some bit =>
      simp only [Option.isSome_some,Bool.true_and,Option.getD_some,Option.toList_some]
      change (if i == w.output.length then bit else readWire w.output i) = readWire (w.output++[bit]) i
      exact (read_appendBit _ _ _).symm

ptime_compile outputUpdateCircuit

end TFNP.MachineWindow
