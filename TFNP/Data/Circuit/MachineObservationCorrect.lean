import TFNP.Data.Circuit.MachineObservationCircuit
import TFNP.Data.Circuit.WindowWireReads

/-! # Reading the finite window's exact machine observation -/

namespace TFNP.MachineWindow

open Turing BooleanCircuit

private theorem inputGroupAny (count target : Nat) (values : Nat → Bool) :
    ((List.range count).any fun i => (i+1 == target) && values i) =
      if 0 < target ∧ target ≤ count then values (target-1) else false := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,inside,same,yes⟩
    have whereTarget : 0 < target ∧ target ≤ count := by omega
    rw [ite_eq_left whereTarget,show target-1 = i by omega]
    exact yes
  · by_cases whereTarget : 0 < target ∧ target ≤ count
    · rw [ite_eq_left whereTarget]
      exact fun yes => ⟨target-1,by omega,by omega,yes⟩
    · simp only [ite_eq_right whereTarget,Bool.false_eq_true,IsEmpty.forall_iff]

private theorem any_congr_on {α : Type} (xs : List α) {f g : α → Bool}
    (same : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x,hx,yes⟩
    exact ⟨x,hx,(same x hx).symm ▸ yes⟩
  · rintro ⟨x,hx,yes⟩
    exact ⟨x,hx,(same x hx) ▸ yes⟩

private theorem readInputPairs {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) :
    s.inputReadPairs.map (fun group => group.any (fun (h,d) => readWire w.encode h && readWire w.encode d)) =
      symbolBits w.cfg.inputSymbol := by
  let bits := w.encode
  let location := w.inputPos.val
  let axes := List.range s.input.length
  have head (i : Nat) (inRange : i ∈ axes) :
      readWire bits (s.inputHeadStart+(i+1)) = (i+1 == location) := by
    have inside : i < input.length := by rw [width]; exact List.mem_range.mp inRange
    exact w.readInputHead width ⟨i+1,by omega⟩
  have get (i : Nat) (inRange : i ∈ axes) : readWire bits i = readWire input i := by
    have inside : i < input.length := by rw [width]; exact List.mem_range.mp inRange
    exact w.readInput ⟨i,inside⟩
  let present := ((axes.map (fun i => (s.inputHeadStart+(i+1),i))).map (fun (h,_) => (h,h))).any
    (fun (h,d) => readWire bits h && readWire bits d)
  let data := (axes.map (fun i => (s.inputHeadStart+(i+1),i))).any
    (fun (h,d) => readWire bits h && readWire bits d)
  have first : present = (if 0 < location ∧ location ≤ s.input.length then true else false) := by
    unfold present
    simp only [List.any_map,Function.comp_def]
    have same := any_congr_on axes
      (f := fun i => readWire bits (s.inputHeadStart+(i+1)) && readWire bits (s.inputHeadStart+(i+1)))
      (g := fun i => (i+1 == location) && true)
      (fun i present => by rw [head i present]; simp)
    rw [same]
    exact inputGroupAny _ _ _
  have second : data = (if 0 < location ∧ location ≤ s.input.length then readWire input (location-1) else false) := by
    unfold data
    simp only [List.any_map,Function.comp_def]
    rw [any_congr_on axes
      (f := fun i => readWire bits (s.inputHeadStart+(i+1)) && readWire bits i)
      (g := fun i => (i+1 == location) && readWire input i)
      (fun i inRange => by rw [head i inRange,get i inRange])]
    exact inputGroupAny _ _ _
  change [present,data] = _
  rw [first,second]
  by_cases inside : 0 < location ∧ location ≤ s.input.length
  · have iBound : location-1 < input.length := by rw [width]; omega
    have cell := Turing.inputSymbolInner (cfg := w.cfg) (location-1) (show location = 1+(location-1) by omega) iBound
    rw [ite_eq_left inside,ite_eq_left inside,cell,symbolBits,readWire,List.getElem?_eq_getElem iBound,Option.getD_some]
  · have endMarker : w.cfg.inputPos.val = 0 ∨ w.cfg.inputPos.val = input.length+1 := by
      have headBound := w.inputPos.isLt
      change location < input.length+2 at headBound
      change location = 0 ∨ location = input.length+1
      omega
    rw [ite_eq_right inside,ite_eq_right inside,Turing.inputSymbol_eq_none_of_boundary (cfg := w.cfg) endMarker]
    rfl

private theorem readOfFn {n : Nat} (values : Fin n → Bool) (i : Fin n) :
    readWire (List.ofFn values) i.val = values i := by
  rw [readWire,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),
    Option.getD_some,List.getElem_ofFn]

theorem Window.readWorkFields {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length)
    (t : Fin s.tapes.length) (i : Fin (2*s.clock.length+1)) :
    readWire w.encode (s.workHeadStart t.val+i.val) = (i.val == (w.heads t).val) ∧
      readWire w.encode (s.workPresentStart t.val+i.val) = (w.cells t i).isSome ∧
      readWire w.encode (s.workDataStart t.val+i.val) = (w.cells t i).getD false := by
  let len := 2*s.clock.length+1
  let head := oneHot len (w.heads t).val
  let present := List.ofFn (fun j => (w.cells t j).isSome)
  let data := List.ofFn (fun j => (w.cells t j).getD false)
  have span : s.workHeadPorts.length = len := s.workWidth
  have hi : i.val < len := i.isLt
  have hw : head.length = len := oneHot_length ..
  have pw : present.length = len := List.length_ofFn
  have atTape (j : Nat) (inside : j < 3*len) :
      readWire w.encode (s.workHeadStart t.val+j) = readWire (head ++ present ++ data) j :=
    w.readWorkTape width t j (by rwa [span])
  constructor
  · rw [atTape i.val (by omega),List.append_assoc,readWire_append_lt _ _ _ (hw.symm ▸ hi)]
    exact readWire_oneHot hi
  · constructor
    · unfold Shape.workPresentStart
      rw [span,Nat.add_assoc,atTape (len+i.val) (by omega),List.append_assoc,← hw,
        readWire_append_add,readWire_append_lt _ _ _ (pw.symm ▸ hi)]
      exact readOfFn _ i
    · unfold Shape.workDataStart Shape.workPresentStart
      rw [span,show s.workHeadStart t.val+len+len+i.val = s.workHeadStart t.val+(len+len+i.val) by omega,
        atTape (len+len+i.val) (by omega),show len+len = (head++present).length by simp only [List.length_append,hw,pw],
        readWire_append_add]
      exact readOfFn _ i

private theorem bankPairs_readAny {n : Nat} (axes : List Unit) (width : axes.length = n)
    (head data : Nat) (bits : Bits) (position : Fin n) (values : Fin n → Bool)
    (heads : ∀ i : Fin n, readWire bits (head+i.val) = (i.val == position.val))
    (dataBits : ∀ i : Fin n, readWire bits (data+i.val) = values i) :
    (bankPairs axes head data).any (fun (h,d) => readWire bits h && readWire bits d) = values position := by
  rw [← any_oneHot_ofFn position values]
  let tests := (bankPairs axes head data).map (fun (h,d) => readWire bits h && readWire bits d)
  have matched : tests = List.ofFn (fun i => (i.val == position.val) && values i) := by
    apply List.ext_getElem
    · simp [tests,bankPairs,width]
    · intro i left right
      have inside : i < n := by simpa only [List.length_ofFn] using right
      simp only [tests,bankPairs,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [heads ⟨i,inside⟩,dataBits ⟨i,inside⟩]
  have collect : tests.any id = (bankPairs axes head data).any (fun (h,d) => readWire bits h && readWire bits d) :=
    List.any_map
  rw [← collect,matched]

private theorem readWorkPairs {s : Shape} {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) (t : Fin s.tapes.length) :
    (s.workReadPairs t.val).map (fun group => group.any (fun (h,d) => readWire w.encode h && readWire w.encode d)) =
      symbolBits (w.cells t (w.heads t)) := by
  let n := 2*s.clock.length+1
  have fields (i : Fin n) := w.readWorkFields width t i
  have heads (i : Fin n) := (fields i).1
  have present := bankPairs_readAny s.workHeadPorts s.workWidth (s.workHeadStart t.val)
    (s.workPresentStart t.val) w.encode (w.heads t) (fun i => (w.cells t i).isSome) heads (fun i => (fields i).2.1)
  have data := bankPairs_readAny s.workHeadPorts s.workWidth (s.workHeadStart t.val)
    (s.workDataStart t.val) w.encode (w.heads t) (fun i => (w.cells t i).getD false) heads (fun i => (fields i).2.2)
  simp only [Shape.workReadPairs,List.map_cons,List.map_nil,present,data]
  cases w.cells t (w.heads t) <;> rfl

theorem observationCircuit_window (s : Shape) {input : Bits} (width : input.length = s.input.length)
    (w : Window s.tapes.length (Fin s.states.length) input s.clock.length) :
    (observationCircuit s).valid = true ∧
      (observationCircuit s).eval w.encode = observationBits w.observation := by
  have fit : w.encode.length = s.ports.length := by rw [Window.encode_length,Shape.ports_size,width]
  have correct := observationCircuit_correct s w.encode fit
  refine ⟨correct.1,correct.2.trans ?_⟩
  have state :
      (wireBank s.statePorts s.stateStart).map (readWire w.encode) = stateBits w.state := by
    apply List.ext_getElem
    · simp [wireBank, Shape.stateWidth,stateBits]
    · intro i lhs rhs
      have within : i < s.states.length+1 := by
        simpa only [stateBits,oneHot_length] using rhs
      simp only [wireBank,List.getElem_map,List.getElem_range]
      rw [w.readState width ⟨i,within⟩,readWire,List.getElem?_eq_getElem rhs,Option.getD_some]
  have range : List.range s.tapes.length = (List.finRange s.tapes.length).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  simp only [observationsFromWires,observationBits,Window.observation,Shape.observePairs,List.map_append,
    state,readInputPairs width w,List.map_flatMap,range,List.flatMap_map,List.append_assoc]
  have work (t : Fin s.tapes.length) :
      (s.workReadPairs t.val).map (fun group => group.any (fun (h,d) => readWire w.encode h && readWire w.encode d)) =
        symbolBits (w.cells t (w.heads t)) := readWorkPairs width w t
  simp only [work,List.ofFn_eq_map,List.flatMap_map]

end TFNP.MachineWindow
