import TFNP.Data.Circuit.Wiring
import TFNP.Reductions.EndOfLineToLeaf.Correctness

/-! # Circuits computing both candidate neighbors of a subdivided line -/

namespace TFNP.EndOfLineToLeaf

open BooleanCircuit

private def taggedInputs (x : EndOfLine.Instance) : BooleanCircuit :=
  identityFor (() :: x.successor.inputs)

private def vertexPins (x : EndOfLine.Instance) : List Nat :=
  (taggedInputs x).outputs.drop 1

private def successorStage (x : EndOfLine.Instance) : BooleanCircuit :=
  ((taggedInputs x).withOutputs (vertexPins x)).plug x.successor

private def inverseStage (x : EndOfLine.Instance) : BooleanCircuit :=
  (successorStage x).plug x.predecessor

private def predecessorStage (x : EndOfLine.Instance) : BooleanCircuit :=
  ((inverseStage x).withOutputs (vertexPins x)).plug x.predecessor

private def flags (x : EndOfLine.Instance) : List BooleanGate :=
  let pos := (predecessorStage x).gates.length
  [.equal (successorStage x).outputs (vertexPins x),
   .equal (inverseStage x).outputs (vertexPins x),
   .not pos, .and (pos + 2) (pos + 1),
   .and 0 (pos + 3), .not (pos + 4)]

private def testStage (x : EndOfLine.Instance) : BooleanCircuit :=
  let base := predecessorStage x
  { base with gates := base.gates ++ flags x }

private def circuits (x : EndOfLine.Instance) : Leaf.Instance :=
  let c := testStage x
  let pos := (predecessorStage x).gates.length
  let payload := c.emitSelectors (pos + 3) (successorStage x).outputs (vertexPins x)
  let second := payload.emitSelectors 0 payload.outputs (predecessorStage x).outputs
  ⟨c.withOutputs ((pos + 5) :: vertexPins x), second.withOutputs ((pos + 5) :: second.outputs)⟩

private def twoVertices : Leaf.Instance :=
  let flip : BooleanCircuit := ⟨[()], [.input 0, .not 0], [1]⟩
  ⟨flip, flip⟩

def build (x : EndOfLine.Instance) : Leaf.Instance :=
  if x.valid && inverseAt x x.zero then circuits x else twoVertices

private theorem widths (x : EndOfLine.Instance) (h : x.valid = true) :
    x.successor.valid = true ∧ x.predecessor.valid = true ∧
    x.successor.outputWidth = x.successor.inputWidth ∧
    x.predecessor.outputWidth = x.successor.inputWidth ∧
    x.successor.inputWidth = x.predecessor.inputWidth := by
  simp only [EndOfLine.Instance.valid, validSelfMap, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.1.1.2.symm,
    h.1.1.1.2.2.symm.trans h.1.1.2.symm, h.1.1.2⟩

private theorem vertexPins_length (x : EndOfLine.Instance) :
    (vertexPins x).length = x.successor.inputWidth := by
  simp [vertexPins, taggedInputs, identityFor, inputWidth]

private theorem successor_outputs_length (x : EndOfLine.Instance) (h : x.valid = true) :
    (successorStage x).outputs.length = x.successor.inputWidth := by
  simpa [successorStage, plug, outputWidth] using (widths x h).2.2.1

private theorem predecessor_outputs_length (x : EndOfLine.Instance) (h : x.valid = true) :
    (predecessorStage x).outputs.length = x.successor.inputWidth := by
  simpa [predecessorStage, plug, outputWidth] using (widths x h).2.2.2.1

private theorem input_lt_succ (x : EndOfLine.Instance) :
    (taggedInputs x).gates.length ≤ (successorStage x).gates.length := by
  simp [successorStage, plug, withOutputs]

private theorem succ_lt_inverse (x : EndOfLine.Instance) :
    (successorStage x).gates.length ≤ (inverseStage x).gates.length := by
  simp [inverseStage, plug]

private theorem inverse_lt_pred (x : EndOfLine.Instance) :
    (inverseStage x).gates.length ≤ (predecessorStage x).gates.length := by
  simp [predecessorStage, plug, withOutputs]

private theorem vertex_pins_bounded (x : EndOfLine.Instance) :
    ∀ i ∈ vertexPins x, i < (taggedInputs x).gates.length := by
  intro i h
  exact pins_bounded _ (identityFor_valid _) i (List.mem_of_mem_drop h)

private theorem stages_valid (x : EndOfLine.Instance) (h : x.valid = true) :
    (successorStage x).valid = true ∧ (inverseStage x).valid = true ∧
      (predecessorStage x).valid = true := by
  obtain ⟨sv, pv, sw, _, eq⟩ := widths x h
  have aValid := withOutputs_valid (taggedInputs x) (vertexPins x)
    (identityFor_valid _) (vertex_pins_bounded x)
  have first : (successorStage x).valid = true :=
    valid_plug _ _ aValid sv (vertexPins_length x)
  have mid : (inverseStage x).valid = true :=
    valid_plug _ _ first pv ((successor_outputs_length x h).trans eq)
  have thirdInput := withOutputs_valid (inverseStage x) (vertexPins x) mid
    (fun i hi => (vertex_pins_bounded x i hi).trans_le ((input_lt_succ x).trans (succ_lt_inverse x)))
  exact ⟨first, mid, valid_plug _ _ thirdInput pv ((vertexPins_length x).trans eq)⟩

private theorem tag_bound (x : EndOfLine.Instance) : 0 < (predecessorStage x).gates.length := by
  have h : 0 < (taggedInputs x).gates.length := by
    simp [taggedInputs, identityFor]
  exact h.trans_le (((input_lt_succ x).trans (succ_lt_inverse x)).trans (inverse_lt_pred x))

private theorem tests_valid (x : EndOfLine.Instance) (valid : x.valid = true) :
    (testStage x).valid = true := by
  obtain ⟨sv, iv, pv⟩ := stages_valid x valid
  let c := predecessorStage x
  have leftBound (i : Nat) (hi : i ∈ (successorStage x).outputs) : i < c.gates.length :=
    (pins_bounded _ sv i hi).trans_le ((succ_lt_inverse x).trans (inverse_lt_pred x))
  have inverseBound (i : Nat) (hi : i ∈ (inverseStage x).outputs) : i < c.gates.length :=
    (pins_bounded _ iv i hi).trans_le (inverse_lt_pred x)
  have rightBound (i : Nat) (hi : i ∈ vertexPins x) : i < c.gates.length :=
    (vertex_pins_bounded x i hi).trans_le
      (((input_lt_succ x).trans (succ_lt_inverse x)).trans (inverse_lt_pred x))
  have cValid := pv
  simp only [BooleanCircuit.valid, Bool.and_eq_true] at cValid
  simp only [BooleanCircuit.valid, Bool.and_eq_true]
  constructor
  · change validGates c.inputWidth 0 (c.gates ++ flags x) = true
    rw [validGates_append, Nat.zero_add, cValid.1, Bool.true_and]
    simp only [flags, validGates, BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨leftBound, rightBound⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial⟩
    · intro i h
      exact (inverseBound i h).trans (Nat.lt_succ_self _)
    · intro i h
      exact (rightBound i h).trans (Nat.lt_succ_self _)
    all_goals
      have h : c.gates.length = (predecessorStage x).gates.length := rfl
      have pos := tag_bound x
      omega
  · change c.outputs.all (fun i => i < (c.gates ++ flags x).length) = true
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro i hi
    exact (pins_bounded c pv i hi).trans_le (by simp)

private theorem selectors_length (c : BooleanCircuit) (condition : Nat) (yes no : List Nat) :
    (c.emitSelectors condition yes no).outputs.length = min yes.length no.length := by
  simp [emitSelectors, selectors]

private theorem selectors_gates_mono (c : BooleanCircuit) (condition : Nat) (yes no : List Nat) :
    c.gates.length ≤ (c.emitSelectors condition yes no).gates.length := by
  simp [emitSelectors]

private theorem inputs_read (x : EndOfLine.Instance) (tag : Bool) (v : Bits)
    (width : v.length = x.successor.inputWidth) :
    (taggedInputs x).wires (tag :: v) = tag :: v := by
  have size : (tag :: v).length = (() :: x.successor.inputs).length := by
    exact congrArg (· + 1) width
  have he := identityFor_eval (() :: x.successor.inputs) (tag :: v) size
  rw [eval_eq_map_wires] at he
  have len : ((taggedInputs x).wires (tag :: v)).length = x.successor.inputs.length + 1 := by
    simp [taggedInputs, identityFor]
  change (List.range (x.successor.inputs.length + 1)).map
    (readWire ((taggedInputs x).wires (tag :: v))) = tag :: v at he
  rw [← len, readRange] at he
  exact he

private theorem eval_input_stage (x : EndOfLine.Instance) (tag : Bool) (v : Bits)
    (width : v.length = x.successor.inputWidth) :
    (vertexPins x).map (readWire ((taggedInputs x).wires (tag :: v))) = v := by
  rw [inputs_read x tag v width]
  change ((List.range (x.successor.inputs.length + 1)).drop 1).map (readWire (tag :: v)) = v
  rw [List.map_drop, ← show (tag :: v).length = x.successor.inputs.length + 1 by simp [width, inputWidth],
    readRange]
  rfl

private theorem stages_eval (x : EndOfLine.Instance) (valid : x.valid = true) (tag : Bool)
    (v : Bits) (width : v.length = x.successor.inputWidth) :
    let c := predecessorStage x
    let bits := c.wires (tag :: v)
    readWire bits 0 = tag ∧
    (vertexPins x).map (readWire bits) = v ∧
    (successorStage x).outputs.map (readWire bits) = x.successor.eval v ∧
    (inverseStage x).outputs.map (readWire bits) = x.predecessor.eval (x.successor.eval v) ∧
    c.outputs.map (readWire bits) = x.predecessor.eval v := by
  obtain ⟨sv, pv, _, _, eq⟩ := widths x valid
  obtain ⟨sValid, iValid, _⟩ := stages_valid x valid
  let a := taggedInputs x
  let pins := vertexPins x
  let s := successorStage x
  let i := inverseStage x
  let p := predecessorStage x
  let input := tag :: v
  have readA (ws : List Nat) (bound : ∀ w ∈ ws, w < a.gates.length) :
      ws.map (readWire (s.wires input)) = ws.map (readWire (a.wires input)) :=
    read_before_plug (a.withOutputs pins) _ input ws bound
  have readS (ws : List Nat) (bound : ∀ w ∈ ws, w < s.gates.length) :
      ws.map (readWire (i.wires input)) = ws.map (readWire (s.wires input)) :=
    read_before_plug s _ input ws bound
  have readI (ws : List Nat) (bound : ∀ w ∈ ws, w < i.gates.length) :
      ws.map (readWire (p.wires input)) = ws.map (readWire (i.wires input)) :=
    read_before_plug (i.withOutputs pins) _ input ws bound
  have all (ws : List Nat) (bound : ∀ j ∈ ws, j < a.gates.length) :
      ws.map (readWire (p.wires input)) = ws.map (readWire (a.wires input)) := by
    rw [readI _ (fun j h => (bound j h).trans_le ((input_lt_succ x).trans (succ_lt_inverse x))),
      readS _ (fun j h => (bound j h).trans_le (input_lt_succ x)), readA _ bound]
  have tagAtA : 0 < a.gates.length := by simp [a, taggedInputs, identityFor]
  have tagRead : readWire (p.wires input) 0 = tag := by
    have eqn := all [0] (by simpa using tagAtA)
    change [readWire (p.wires input) 0] = [readWire (a.wires input) 0] at eqn
    rw [inputs_read x tag v width] at eqn
    exact (List.cons.inj eqn).1
  have pinsRead : pins.map (readWire (p.wires input)) = v :=
    (all pins (vertex_pins_bounded x)).trans (eval_input_stage x tag v width)
  have succEval : s.eval input = x.successor.eval v := by
    have aValid := withOutputs_valid a pins (identityFor_valid _) (vertex_pins_bounded x)
    rw [show s = (a.withOutputs pins).plug x.successor from rfl,
      eval_plug _ _ input aValid sv (vertexPins_length x)]
    change x.successor.eval (pins.map (readWire (a.wires input))) = _
    rw [eval_input_stage x tag v width]
  have succRead : s.outputs.map (readWire (p.wires input)) = x.successor.eval v := by
    have bounds := pins_bounded s sValid
    rw [readI _ (fun j h => (bounds j h).trans_le (succ_lt_inverse x)), readS _ bounds]
    exact succEval
  have inverseEval : i.eval input = x.predecessor.eval (x.successor.eval v) := by
    rw [show i = s.plug x.predecessor from rfl,
      eval_plug _ _ input sValid pv ((successor_outputs_length x valid).trans eq), succEval]
  have invRead : i.outputs.map (readWire (p.wires input)) = x.predecessor.eval (x.successor.eval v) := by
    rw [readI _ (pins_bounded i iValid)]
    exact inverseEval
  have predEval : p.eval input = x.predecessor.eval v := by
    have pinsAtI (j : Nat) (hj : j ∈ pins) : j < i.gates.length :=
      (vertex_pins_bounded x j hj).trans_le ((input_lt_succ x).trans (succ_lt_inverse x))
    have iValid' := withOutputs_valid i pins iValid pinsAtI
    rw [show p = (i.withOutputs pins).plug x.predecessor from rfl,
      eval_plug _ _ input iValid' pv ((vertexPins_length x).trans eq)]
    change x.predecessor.eval (pins.map (readWire (i.wires input))) = _
    rw [← readI _ pinsAtI, pinsRead]
  exact ⟨tagRead, pinsRead, succRead, invRead, predEval⟩

private theorem flags_eval (x : EndOfLine.Instance) (valid : x.valid = true)
    (tag : Bool) (v : Bits) (width : v.length = x.successor.inputWidth) :
    let p := predecessorStage x
    let bitValues := p.wires (tag :: v)
    let same := x.successor.eval v == v
    let inverse := inverseAt x v
    let keep := active x v
    (testStage x).wires (tag :: v) =
      bitValues ++ [same, inverse, !same, keep, tag && keep, !(tag && keep)] := by
  obtain ⟨tagRead, inputRead, succRead, inverseRead, _⟩ := stages_eval x valid tag v width
  let p := predecessorStage x
  let bits := p.wires (tag :: v)
  let same := x.successor.eval v == v
  let inv := inverseAt x v
  let keep := active x v
  have bitsLength : bits.length = p.gates.length := wires_length _ _
  have test1 : (BooleanGate.equal (successorStage x).outputs (vertexPins x)).eval (tag :: v) bits = same := by
    change ((successorStage x).outputs.map (readWire bits) == (vertexPins x).map (readWire bits)) = same
    rw [succRead, inputRead]
  have test2 :
      (BooleanGate.equal (inverseStage x).outputs (vertexPins x)).eval (tag :: v) (bits ++ [same]) = inv := by
    change ((inverseStage x).outputs.map (readWire (bits ++ [same])) ==
      (vertexPins x).map (readWire (bits ++ [same]))) = inv
    have bounds := stages_valid x valid
    rw [readWire_map_append_lt, readWire_map_append_lt, inverseRead, inputRead]
    · rfl
    · intro j hj
      rw [bitsLength]
      exact (vertex_pins_bounded x j hj).trans_le
        (((input_lt_succ x).trans (succ_lt_inverse x)).trans (inverse_lt_pred x))
    · intro j hj
      rw [bitsLength]
      exact (pins_bounded _ bounds.2.1 j hj).trans_le (inverse_lt_pred x)
  change evalGates (tag :: v) [] (p.gates ++ flags x) = _
  rw [evalGates_append]
  change evalGates (tag :: v) bits (flags x) = _
  unfold flags
  rw [evalGates, test1, evalGates, test2]
  simp only [evalGates, List.append_assoc]
  have read (tail : Bits) (n : Nat) :
      readWire (bits ++ tail) (p.gates.length + n) = readWire tail n := by
    rw [← bitsLength, readWire_append_add]
  have readZero (tail : Bits) : readWire (bits ++ tail) 0 = tag := by
    rw [readWire_append_lt, tagRead]
    rw [bitsLength]
    exact tag_bound x
  have readTest (tail : Bits) : readWire (bits ++ tail) p.gates.length = readWire tail 0 := by
    simpa only [Nat.add_zero] using read tail 0
  have lookup (xs : Bits) (i : Nat) : xs[i]?.getD false = readWire xs i := rfl
  have pos : (predecessorStage x).gates.length = p.gates.length := rfl
  simp only [BooleanGate.eval, lookup, List.singleton_append, pos, read, readZero, readTest]
  rfl


private theorem testStage_length (x : EndOfLine.Instance) :
    (testStage x).gates.length = (predecessorStage x).gates.length + 6 := by
  simp [testStage, flags]

private theorem layouts (x : EndOfLine.Instance) (valid : x.valid = true) : Layout x (circuits x) := by
  let c := testStage x
  let p := predecessorStage x
  let pos := p.gates.length
  let yesPins := (successorStage x).outputs
  let vertex := vertexPins x
  let ds := c.emitSelectors (pos + 3) yesPins vertex
  let es := ds.emitSelectors 0 ds.outputs p.outputs
  have cLen : c.gates.length = pos + 6 := testStage_length x
  have cv := tests_valid x valid
  obtain ⟨sv, _, pv⟩ := stages_valid x valid
  have yesBound (j : Nat) (hj : j ∈ yesPins) : j < pos :=
    (pins_bounded _ sv j hj).trans_le ((succ_lt_inverse x).trans (inverse_lt_pred x))
  have vertexBound (j : Nat) (hj : j ∈ vertex) : j < pos :=
    (vertex_pins_bounded x j hj).trans_le
      (((input_lt_succ x).trans (succ_lt_inverse x)).trans (inverse_lt_pred x))
  have predBound (j : Nat) (hj : j ∈ p.outputs) : j < pos := pins_bounded _ pv j hj
  have flagInC : pos + 5 < c.gates.length := by omega
  have activeInC : pos + 3 < c.gates.length := by omega
  have zeroInC : 0 < c.gates.length := by omega
  have yesInC (j : Nat) (hj : j ∈ yesPins) : j < c.gates.length := by
    have := yesBound j hj
    omega
  have vertexInC (j : Nat) (hj : j ∈ vertex) : j < c.gates.length := by
    have := vertexBound j hj
    omega
  have predInC (j : Nat) (hj : j ∈ p.outputs) : j < c.gates.length := by
    have := predBound j hj
    omega
  have dsValid := emitSelectors_valid c (pos + 3) yesPins vertex cv activeInC yesInC vertexInC
  have dsLe := selectors_gates_mono c (pos + 3) yesPins vertex
  have esLe := selectors_gates_mono ds 0 ds.outputs p.outputs
  have yesLength := successor_outputs_length x valid
  have vertexLength := vertexPins_length x
  have predLength := predecessor_outputs_length x valid
  have dsLength : ds.outputs.length = x.successor.inputWidth := by
    rw [selectors_length, yesLength, vertexLength, min_self]
  have esLength : es.outputs.length = x.successor.inputWidth := by
    rw [selectors_length, dsLength, predLength, min_self]
  have esValid := emitSelectors_valid ds 0 ds.outputs p.outputs dsValid (zeroInC.trans_le dsLe)
    (pins_bounded _ dsValid) (fun j hj => (predInC j hj).trans_le dsLe)
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro tag v len
    obtain ⟨_, vRead, _, _, _⟩ := stages_eval x valid tag v len
    let input := tag :: v
    let head := !(tag && active x v)
    have data := flags_eval x valid tag v len
    have tagRead : readWire (c.wires input) (pos + 5) = head := by
      dsimp only [pos]
      rw [data, ← wires_length p input]
      exact (readWire_append_add _ _ 5).trans rfl
    have vertexRead : vertex.map (readWire (c.wires input)) = v := by
      rw [data, readWire_map_append_lt, vRead]
      intro j hj
      simpa only [wires_length] using vertexBound j hj
    change readWire (c.wires input) (pos + 5) :: vertex.map (readWire (c.wires input)) = _
    rw [tagRead, vertexRead]
    rfl
  · intro tag v len
    obtain ⟨tagRead, vRead, sRead, _, pRead⟩ := stages_eval x valid tag v len
    let input := tag :: v
    let head := !(tag && active x v)
    have data := flags_eval x valid tag v len
    have headInC : readWire (c.wires input) (pos + 5) = head := by
      dsimp only [pos]
      rw [data, ← wires_length p input]
      exact (readWire_append_add _ _ 5).trans rfl
    have headInDs : readWire (ds.wires input) (pos + 5) = head := by
      have eq := read_before_emitSelectors c input (pos + 3) yesPins vertex [pos + 5]
        (by simpa using flagInC)
      exact (List.cons.inj eq).1.trans headInC
    have headInEs : readWire (es.wires input) (pos + 5) = head := by
      have eq := read_before_emitSelectors ds input 0 ds.outputs p.outputs [pos + 5]
        (by simpa using flagInC.trans_le dsLe)
      exact (List.cons.inj eq).1.trans headInDs
    have tagInC : readWire (c.wires input) 0 = tag := by
      rw [data, readWire_append_lt, tagRead]
      simpa only [wires_length] using tag_bound x
    have tagInDs : readWire (ds.wires input) 0 = tag := by
      have eq := read_before_emitSelectors c input (pos + 3) yesPins vertex [0]
        (by simpa using zeroInC)
      exact (List.cons.inj eq).1.trans tagInC
    have activeInCValue : readWire (c.wires input) (pos + 3) = active x v := by
      dsimp only [pos]
      rw [data, ← wires_length p input]
      exact (readWire_append_add _ _ 3).trans rfl
    have before (ws : List Nat) (bounds : ∀ j ∈ ws, j < pos) :
        ws.map (readWire (c.wires input)) = ws.map (readWire (p.wires input)) := by
      rw [data, readWire_map_append_lt]
      simpa only [wires_length] using bounds
    have dsEval : ds.eval input = if active x v then x.successor.eval v else v := by
      rw [emitSelectors_eval _ _ _ _ _ activeInC yesInC vertexInC (yesLength.trans vertexLength.symm),
        activeInCValue, before _ yesBound, before _ vertexBound, sRead, vRead]
    have predInDs : p.outputs.map (readWire (ds.wires input)) = x.predecessor.eval v := by
      rw [read_before_emitSelectors c input (pos + 3) yesPins vertex p.outputs predInC,
        before _ predBound]
      exact pRead
    have esEval : es.eval input = if tag then (if active x v then x.successor.eval v else v)
        else x.predecessor.eval v := by
      rw [emitSelectors_eval _ _ _ _ _ (zeroInC.trans_le dsLe) (pins_bounded _ dsValid)
        (fun j hj => (predInC j hj).trans_le dsLe) (dsLength.trans predLength.symm),
        tagInDs, predInDs, ← eval_eq_map_wires, dsEval]
    change readWire (es.wires input) (pos + 5) :: es.eval input = _
    rw [headInEs, esEval]
    cases tag <;> cases h : active x v <;> simp [head, secondNeighbor, h]
  · change (c.withOutputs ((pos + 5) :: vertex)).validSelfMap = true
    refine Bool.and_eq_true_iff.mpr ⟨withOutputs_valid _ _ cv ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact flagInC
      · exact vertexInC i h
    · change (x.successor.inputs.length + 1 == vertex.length + 1) = true
      simp only [beq_iff_eq, Nat.add_right_cancel_iff]
      exact vertexLength.symm
  · change (es.withOutputs ((pos + 5) :: es.outputs)).validSelfMap = true
    refine Bool.and_eq_true_iff.mpr ⟨withOutputs_valid _ _ esValid ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact flagInC.trans_le (dsLe.trans esLe)
      · exact pins_bounded _ esValid i h
    · change (x.successor.inputs.length + 1 == es.outputs.length + 1) = true
      simp [esLength, inputWidth]

theorem build_layout (x : EndOfLine.Instance) (valid : x.valid = true)
    (start : inverseAt x x.zero = true) : Layout x (build x) := by
  simpa [build, valid, start] using layouts x valid

end TFNP.EndOfLineToLeaf
