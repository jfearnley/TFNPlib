import TFNP.Data.Circuit.Boolean

/-!
# Boolean circuit wiring

Inline a gate block using wires that are already available for its inputs.
References inside the block are shifted, and input gates become copies of
the supplied wires.
-/

namespace TFNP.BooleanCircuit

def readWire (values : Bits) (wire : Nat) : Bool := values[wire]?.getD false

def wireFor (pins : List Nat) (port : Nat) : Nat := pins[port]?.getD 0

def inlineGate (offset : Nat) (pins : List Nat) : BooleanGate → BooleanGate
  | .input port => .and (wireFor pins port) (wireFor pins port)
  | .const b => .const b
  | .not wire => .not (offset + wire)
  | .and left right => .and (offset + left) (offset + right)
  | .or left right => .or (offset + left) (offset + right)
  | .equal left right => .equal (left.map (offset + ·)) (right.map (offset + ·))
  | .select condition yes no => .select (offset + condition) (offset + yes) (offset + no)

def inlineGates (offset : Nat) (pins : List Nat) (gates : List BooleanGate) : List BooleanGate :=
  gates.map (inlineGate offset pins)

theorem evalGates_append (inputs values : Bits) (left right : List BooleanGate) :
    evalGates inputs values (left ++ right) = evalGates inputs (evalGates inputs values left) right := by
  induction left generalizing values with
  | nil => rfl
  | cons g gs ih => exact ih _

@[simp] theorem evalGates_length (inputs values : Bits) (gates : List BooleanGate) :
    (evalGates inputs values gates).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => rfl
  | cons gate gates ih => simp [evalGates, ih, Nat.add_right_comm, Nat.add_assoc]

theorem validGates_append (ports position : Nat) (left right : List BooleanGate) :
    validGates ports position (left ++ right) =
      (validGates ports position left && validGates ports (position + left.length) right) := by
  induction left generalizing position with
  | nil => simp [validGates]
  | cons gate remaining ih =>
    simp only [List.cons_append, validGates, ih, List.length_cons, Bool.and_assoc]
    congr 3
    omega

theorem readWire_append_lt (a b : Bits) (i : Nat) (h : i < a.length) :
    readWire (a ++ b) i = readWire a i := by
  simp only [readWire, List.getElem?_append_left h]

theorem readWire_append_add (a b : Bits) (i : Nat) :
    readWire (a ++ b) (a.length + i) = readWire b i := by
  simp [readWire, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem readWire_pins (a : Bits) (pins : List Nat) (i : Nat) (h : i < pins.length) :
    readWire (pins.map (readWire a)) i = readWire a (wireFor pins i) := by
  simp [readWire, wireFor, List.getElem?_eq_getElem h]

private theorem inlineGate_eval (inputs a b : Bits) (pins : List Nat) (gate : BooleanGate)
    (pinBound : ∀ i, i < pins.length → wireFor pins i < a.length)
    (ready : gate.ready pins.length b.length = true) :
    (inlineGate a.length pins gate).eval inputs (a ++ b) =
      gate.eval (pins.map (readWire a)) b := by
  cases gate with
  | input i =>
    have hi : i < pins.length := by simpa [BooleanGate.ready] using ready
    change (readWire (a ++ b) (wireFor pins i) && readWire (a ++ b) (wireFor pins i)) =
      readWire (pins.map (readWire a)) i
    rw [readWire_append_lt a b _ (pinBound i hi), readWire_pins a pins i hi, Bool.and_self]
  | const b => rfl
  | not i =>
    change (!readWire (a ++ b) (a.length + i)) = (!readWire b i)
    rw [readWire_append_add]
  | and i j =>
    change (readWire (a ++ b) (a.length + i) && readWire (a ++ b) (a.length + j)) =
      (readWire b i && readWire b j)
    rw [readWire_append_add, readWire_append_add]
  | or i j =>
    change (readWire (a ++ b) (a.length + i) || readWire (a ++ b) (a.length + j)) =
      (readWire b i || readWire b j)
    rw [readWire_append_add, readWire_append_add]
  | equal left right =>
    change ((left.map (a.length + ·)).map (readWire (a ++ b)) ==
        (right.map (a.length + ·)).map (readWire (a ++ b))) =
      (left.map (readWire b) == right.map (readWire b))
    have read : readWire (a ++ b) ∘ (a.length + ·) = readWire b :=
      funext (readWire_append_add a b)
    rw [List.map_map, List.map_map, read]
  | select condition yes no =>
    change (if readWire (a ++ b) (a.length + condition) then readWire (a ++ b) (a.length + yes)
      else readWire (a ++ b) (a.length + no)) =
      (if readWire b condition then readWire b yes else readWire b no)
    rw [readWire_append_add, readWire_append_add, readWire_append_add]

theorem evalGates_inline (inputs a b : Bits) (pins : List Nat) (gates : List BooleanGate)
    (pinBound : ∀ i, i < pins.length → wireFor pins i < a.length)
    (valid : validGates pins.length b.length gates = true) :
    evalGates inputs (a ++ b) (inlineGates a.length pins gates) =
      a ++ evalGates (pins.map (readWire a)) b gates := by
  induction gates generalizing b with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨ready, restValid⟩ : g.ready pins.length b.length = true ∧
        validGates pins.length (b.length + 1) gs = true := by
      simpa only [validGates, Bool.and_eq_true] using valid
    simp only [inlineGates, List.map_cons, evalGates]
    rw [inlineGate_eval inputs a b pins g pinBound ready, List.append_assoc]
    apply ih
    simpa using restValid

theorem validGates_inline (ports offset position : Nat) (pins : List Nat) (gates : List BooleanGate)
    (pinBound : ∀ i, i < pins.length → wireFor pins i < offset)
    (valid : validGates pins.length position gates = true) :
    validGates ports (offset + position) (inlineGates offset pins gates) = true := by
  induction gates generalizing position with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨ready, restValid⟩ : g.ready pins.length position = true ∧
        validGates pins.length (position + 1) gs = true := by
      simpa only [validGates, Bool.and_eq_true] using valid
    simp only [inlineGates, List.map_cons, validGates, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases g with
      | input i =>
        have hi : i < pins.length := by simpa [BooleanGate.ready] using ready
        have wireReady := (pinBound i hi).trans_le (Nat.le_add_right offset position)
        simp [inlineGate, BooleanGate.ready, wireReady]
      | const b => rfl
      | not i =>
        have h : i < position := by simpa [BooleanGate.ready] using ready
        simpa [inlineGate, BooleanGate.ready] using Nat.add_lt_add_left h offset
      | and i j | or i j =>
        simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
        simpa [inlineGate, BooleanGate.ready] using
          And.intro (Nat.add_lt_add_left ready.1 offset) (Nat.add_lt_add_left ready.2 offset)
      | equal left right =>
        simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ready
        simp only [inlineGate, BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, List.mem_map,
          decide_eq_true_eq]
        constructor
        · rintro wire ⟨i, hi, eq⟩
          rw [← eq]
          exact Nat.add_lt_add_left (ready.1 i hi) offset
        · rintro wire ⟨i, hi, eq⟩
          rw [← eq]
          exact Nat.add_lt_add_left (ready.2 i hi) offset
      | select condition yes no =>
        simp only [inlineGate, BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready ⊢
        exact ⟨⟨Nat.add_lt_add_left ready.1.1 offset, Nat.add_lt_add_left ready.1.2 offset⟩,
          Nat.add_lt_add_left ready.2 offset⟩
    · simpa only [Nat.add_assoc, inlineGates] using ih (position + 1) restValid

/-- Append the gates of `next` to `base`, using the outputs of `base`
as the inputs of `next`. -/
def plug (base next : BooleanCircuit) : BooleanCircuit where
  inputs := base.inputs
  gates := base.gates ++ inlineGates base.gates.length base.outputs next.gates
  outputs := next.outputs.map fun wire => base.gates.length + wire

theorem outputs_bounded (c : BooleanCircuit) (h : c.valid = true) :
    ∀ i, i < c.outputs.length → wireFor c.outputs i < c.gates.length := by
  intro i hi
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have member : c.outputs[i] ∈ c.outputs := List.getElem_mem hi
  simpa [wireFor, List.getElem?_eq_getElem hi] using h.2 _ member

theorem eval_plug (base next : BooleanCircuit) (input : Bits)
    (baseValid : base.valid = true) (nextValid : next.valid = true)
    (width : base.outputWidth = next.inputWidth) :
    (base.plug next).eval input = next.eval (base.eval input) := by
  let values := evalGates input [] base.gates
  have length : values.length = base.gates.length := by simp [values]
  have valid : validGates base.outputs.length ([] : Bits).length next.gates = true := by
    have h := nextValid
    simp only [valid, Bool.and_eq_true] at h
    change base.outputs.length = next.inputWidth at width
    simpa only [width, List.length_nil] using h.1
  have pinBound (i : Nat) (hi : i < base.outputs.length) :
      wireFor base.outputs i < values.length := length ▸ base.outputs_bounded baseValid i hi
  change (next.outputs.map (fun wire => base.gates.length + wire)).map
    (readWire (evalGates input [] (base.gates ++ inlineGates base.gates.length base.outputs next.gates)))
      = next.outputs.map (readWire (evalGates (base.outputs.map (readWire values)) [] next.gates))
  rw [evalGates_append]
  have gateEval := evalGates_inline input values [] base.outputs next.gates pinBound valid
  rw [List.append_nil, length] at gateEval
  rw [gateEval, List.map_map]
  apply List.map_congr_left
  intro wire _
  change readWire (values ++ _) (base.gates.length + wire) = _
  rw [← length, readWire_append_add]

theorem valid_plug (base next : BooleanCircuit) (baseValid : base.valid = true)
    (nextValid : next.valid = true) (width : base.outputWidth = next.inputWidth) :
    (base.plug next).valid = true := by
  have pins := base.outputs_bounded baseValid
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at baseValid nextValid
  change base.outputs.length = next.inputWidth at width
  simp only [valid, Bool.and_eq_true]
  constructor
  · change validGates base.inputWidth 0
      (base.gates ++ inlineGates base.gates.length base.outputs next.gates) = true
    rw [validGates_append, Nat.zero_add]
    have extended := validGates_inline base.inputWidth base.gates.length 0 base.outputs
      next.gates pins (by simpa only [width] using nextValid.1)
    rw [baseValid.1, Bool.true_and]
    simpa only [Nat.add_zero] using extended
  · change ((next.outputs.map (fun wire => base.gates.length + wire)).all
      (fun wire => wire < (base.gates ++ inlineGates base.gates.length base.outputs next.gates).length)) = true
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq, List.length_append, inlineGates,
      List.length_map]
    rintro _ ⟨i, hi, rfl⟩
    exact Nat.add_lt_add_left (nextValid.2 i hi) _


/-- Read a contiguous block whose length is known from its list representation. -/
theorem readRange (bits : Bits) : (List.range bits.length).map (readWire bits) = bits := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp [readWire, List.getElem_map, List.getElem?_eq_getElem hr]

def identityFor (ports : List Unit) : BooleanCircuit :=
  ⟨ports, (List.range ports.length).map BooleanGate.input, List.range ports.length⟩

private theorem eval_inputGates (inputs values : Bits) (pins : List Nat) :
    evalGates inputs values (pins.map BooleanGate.input) = values ++ pins.map (readWire inputs) := by
  induction pins generalizing values with
  | nil => simp [evalGates]
  | cons i pins ih =>
    simp only [List.map_cons, evalGates, ih, BooleanGate.eval, readWire]
    simp [List.append_assoc]

private theorem valid_inputGates (ports position : Nat) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < ports) : validGates ports position (pins.map BooleanGate.input) = true := by
  induction pins generalizing position with
  | nil => rfl
  | cons i pins ih =>
    simp only [List.map_cons, validGates, Bool.and_eq_true, BooleanGate.ready, decide_eq_true_eq]
    exact ⟨bounds i (List.mem_cons_self ..), ih (position + 1) fun j h => bounds j (List.mem_cons_of_mem _ h)⟩

@[simp] theorem identityFor_valid (ports : List Unit) : (identityFor ports).valid = true := by
  simp only [identityFor, valid, inputWidth, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.length_map, List.length_range]
  exact ⟨valid_inputGates _ _ _ (fun i hi => List.mem_range.mp hi), fun _ hi => List.mem_range.mp hi⟩

@[simp] theorem identityFor_eval (ports : List Unit) (input : Bits) (h : input.length = ports.length) :
    (identityFor ports).eval input = input := by
  change (List.range ports.length).map
    (readWire (evalGates input [] ((List.range ports.length).map BooleanGate.input))) = _
  rw [eval_inputGates, List.nil_append, ← h, readRange, readRange]

theorem readWire_map_append_lt (a b : Bits) (wires : List Nat)
    (bounds : ∀ wire ∈ wires, wire < a.length) :
    wires.map (readWire (a ++ b)) = wires.map (readWire a) := by
  apply List.map_congr_left
  intro i hi
  exact readWire_append_lt a b i (bounds i hi)

def selectors (condition : Nat) (yes no : List Nat) : List BooleanGate :=
  (yes.zip no).map fun (y, n) => .select condition y n

theorem read_selectors (condition : Nat) (inputs before : Bits) (yes no : List Nat)
    (hc : condition < before.length) (hy : ∀ y ∈ yes, y < before.length)
    (hn : ∀ n ∈ no, n < before.length) :
    evalGates inputs before (selectors condition yes no) =
      before ++ (yes.zip no).map (fun (y, n) =>
        if readWire before condition then readWire before y else readWire before n) := by
  induction yes generalizing before no with
  | nil => simp [selectors, evalGates]
  | cons y yes ih =>
    cases no with
    | nil => simp [selectors, evalGates]
    | cons n no =>
      have ybound := hy y (List.mem_cons_self ..)
      have nbound := hn n (List.mem_cons_self ..)
      let output := if readWire before condition then readWire before y else readWire before n
      change evalGates inputs (before ++ [output]) (selectors condition yes no) =
        before ++ output :: _
      rw [ih (before ++ [output]) no (hc.trans_le (by simp))]
      · rw [List.append_assoc]
        congr 1
        change output :: (yes.zip no).map _ = _
        congr 1
        apply List.map_congr_left
        intro pair hpair
        have member := List.of_mem_zip (show (pair.1, pair.2) ∈ yes.zip no from hpair)
        have leftBound := hy pair.1 (List.mem_cons_of_mem _ member.1)
        have rightBound := hn pair.2 (List.mem_cons_of_mem _ member.2)
        simp only [readWire_append_lt before [output] _ hc,
          readWire_append_lt before [output] _ leftBound,
          readWire_append_lt before [output] _ rightBound]
      · intro i hi
        exact (hy i (List.mem_cons_of_mem _ hi)).trans_le (by simp)
      · intro i hi
        exact (hn i (List.mem_cons_of_mem _ hi)).trans_le (by simp)

theorem valid_selectors (ports position condition : Nat) (yes no : List Nat)
    (hc : condition < position) (hy : ∀ y ∈ yes, y < position)
    (hn : ∀ n ∈ no, n < position) :
    validGates ports position (selectors condition yes no) = true := by
  induction yes generalizing position no with
  | nil => rfl
  | cons y ys ih =>
    cases no with
    | nil => rfl
    | cons n ns =>
      change ((BooleanGate.select condition y n).ready ports position &&
        validGates ports (position + 1) (selectors condition ys ns)) = true
      simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hc, hy y (List.mem_cons_self ..)⟩, hn n (List.mem_cons_self ..)⟩, ?_⟩
      exact ih (position + 1) ns (by omega)
        (fun i hi => (hy i (List.mem_cons_of_mem _ hi)).trans (Nat.lt_succ_self _))
        (fun i hi => (hn i (List.mem_cons_of_mem _ hi)).trans (Nat.lt_succ_self _))

theorem pins_bounded (c : BooleanCircuit) (valid : c.valid = true) :
    ∀ i ∈ c.outputs, i < c.gates.length := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  exact valid.2

theorem evalGates_extends (inputs values : Bits) (gates : List BooleanGate) :
    ∃ extra, evalGates inputs values gates = values ++ extra := by
  induction gates generalizing values with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons gate gates ih =>
    obtain ⟨tail, h⟩ := ih (values ++ [gate.eval inputs values])
    exact ⟨gate.eval inputs values :: tail, by rw [evalGates, h, List.append_assoc]; rfl⟩

theorem read_before_plug (c d : BooleanCircuit) (v : Bits) (wires : List Nat)
    (bounds : ∀ i ∈ wires, i < c.gates.length) :
    wires.map (readWire (evalGates v [] (c.plug d).gates)) =
      wires.map (readWire (evalGates v [] c.gates)) := by
  change wires.map (readWire (evalGates v [] (c.gates ++ _))) = _
  rw [evalGates_append]
  obtain ⟨tail, eq⟩ := evalGates_extends v (evalGates v [] c.gates)
    (inlineGates c.gates.length c.outputs d.gates)
  rw [eq, readWire_map_append_lt]
  simpa using bounds

end TFNP.BooleanCircuit
