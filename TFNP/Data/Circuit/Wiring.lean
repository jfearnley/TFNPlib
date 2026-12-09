import TFNP.Data.Circuit.Builder

/-! # Appending single gates and parallel selectors to a Boolean circuit -/

namespace TFNP.BooleanCircuit

def withOutputs (c : BooleanCircuit) (outputs : List Nat) : BooleanCircuit :=
  { c with outputs := outputs }

def emit (c : BooleanCircuit) (gate : BooleanGate) : BooleanCircuit :=
  { c with gates := c.gates ++ [gate] }

def emitSelectors (c : BooleanCircuit) (condition : Nat) (yes no : List Nat) : BooleanCircuit :=
  let pack := selectors condition yes no
  ⟨c.inputs, c.gates ++ pack, (List.range pack.length).map (c.gates.length + ·)⟩

def wires (c : BooleanCircuit) (v : Bits) : Bits := evalGates v [] c.gates

@[simp] theorem wires_length (c : BooleanCircuit) (v : Bits) :
    (c.wires v).length = c.gates.length := by simp [wires]

@[simp] theorem wires_emit (c : BooleanCircuit) (gate : BooleanGate) (v : Bits) :
    (c.emit gate).wires v = c.wires v ++ [gate.eval v (c.wires v)] := by
  change evalGates v [] (c.gates ++ [gate]) = _
  rw [evalGates_append]
  rfl

@[simp] theorem wires_withOutputs (c : BooleanCircuit) (outputs : List Nat) (v : Bits) :
    (c.withOutputs outputs).wires v = c.wires v := rfl

@[simp] theorem eval_eq_map_wires (c : BooleanCircuit) (v : Bits) :
    c.eval v = c.outputs.map (readWire (c.wires v)) := rfl

theorem withOutputs_valid (c : BooleanCircuit) (outputs : List Nat) (valid : c.valid = true)
    (bounds : ∀ w ∈ outputs, w < c.gates.length) : (c.withOutputs outputs).valid = true := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  exact ⟨valid.1, bounds⟩

theorem emit_valid (c : BooleanCircuit) (g : BooleanGate) (valid : c.valid = true)
    (ready : g.ready c.inputWidth c.gates.length = true) : (c.emit g).valid = true := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  constructor
  · change validGates c.inputWidth 0 (c.gates ++ [g]) = true
    rw [validGates_append, valid.1, Bool.true_and, Nat.zero_add]
    simpa [validGates] using ready
  · intro i h
    exact (valid.2 i h).trans_le (by change c.gates.length ≤ (c.gates ++ [g]).length; simp)

theorem emitSelectors_valid (c : BooleanCircuit) (condition : Nat) (yes no : List Nat)
    (valid : c.valid = true) (conditionBound : condition < c.gates.length)
    (yesBound : ∀ i ∈ yes, i < c.gates.length) (noBound : ∀ i ∈ no, i < c.gates.length) :
    (c.emitSelectors condition yes no).valid = true := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  constructor
  · change validGates c.inputWidth 0 (c.gates ++ selectors condition yes no) = true
    rw [validGates_append, valid.1, Bool.true_and, Nat.zero_add]
    exact valid_selectors _ _ _ _ _ conditionBound yesBound noBound
  · simp only [emitSelectors, List.mem_map, List.mem_range, List.length_append]
    rintro _ ⟨i, hi, rfl⟩
    exact Nat.add_lt_add_left hi _

theorem read_emit_lt (c : BooleanCircuit) (g : BooleanGate) (v : Bits) (wire : Nat)
    (h : wire < c.gates.length) : readWire ((c.emit g).wires v) wire = readWire (c.wires v) wire := by
  rw [wires_emit, readWire_append_lt]
  simpa using h

theorem read_emit_last (c : BooleanCircuit) (g : BooleanGate) (v : Bits) :
    readWire ((c.emit g).wires v) c.gates.length = g.eval v (c.wires v) := by
  rw [wires_emit, ← wires_length c v]
  exact (by
    simpa only [Nat.add_zero] using
      (readWire_append_add (c.wires v) [g.eval v (c.wires v)] 0).trans (show
        readWire [g.eval v (c.wires v)] 0 = g.eval v (c.wires v) from rfl))

theorem map_read_emit (c : BooleanCircuit) (g : BooleanGate) (v : Bits) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < c.gates.length) :
    pins.map (readWire ((c.emit g).wires v)) = pins.map (readWire (c.wires v)) := by
  apply List.map_congr_left
  exact fun i h => read_emit_lt _ _ _ _ (bounds i h)

theorem read_before_emitSelectors (c : BooleanCircuit) (v : Bits)
    (condition : Nat) (yes no pins : List Nat) (bounds : ∀ i ∈ pins, i < c.gates.length) :
    pins.map (readWire ((c.emitSelectors condition yes no).wires v)) =
      pins.map (readWire (c.wires v)) := by
  change pins.map (readWire (evalGates v [] (c.gates ++ _))) = _
  rw [evalGates_append]
  obtain ⟨tail, he⟩ := evalGates_extends v (c.wires v) (selectors condition yes no)
  change pins.map (readWire (evalGates v (c.wires v) _)) = _
  rw [he, readWire_map_append_lt]
  simpa using bounds

theorem emitSelectors_eval (c : BooleanCircuit) (v : Bits) (condition : Nat) (yes no : List Nat)
    (conditionBound : condition < c.gates.length)
    (yesBound : ∀ i ∈ yes, i < c.gates.length) (noBound : ∀ i ∈ no, i < c.gates.length)
    (lengths : yes.length = no.length) :
    (c.emitSelectors condition yes no).eval v =
      if readWire (c.wires v) condition then yes.map (readWire (c.wires v))
      else no.map (readWire (c.wires v)) := by
  let prefixValues := c.wires v
  let output := (yes.zip no).map fun (y, n) =>
    if readWire prefixValues condition then readWire prefixValues y else readWire prefixValues n
  have read := read_selectors condition v prefixValues yes no
    (by simpa [prefixValues] using conditionBound)
    (by simpa [prefixValues] using yesBound) (by simpa [prefixValues] using noBound)
  change ((List.range (selectors condition yes no).length).map (c.gates.length + ·)).map
    (readWire (evalGates v [] (c.gates ++ selectors condition yes no))) = _
  rw [evalGates_append]
  rw [show evalGates v (evalGates v [] c.gates) (selectors condition yes no) =
    prefixValues ++ output from read, List.map_map, ← wires_length c v]
  rw [show readWire (prefixValues ++ output) ∘ (prefixValues.length + ·) = readWire output from
    funext (readWire_append_add prefixValues output)]
  rw [show (selectors condition yes no).length = output.length from by simp [output, selectors], readRange]
  unfold output
  cases choose : readWire prefixValues condition with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (yes.zip no).map (readWire prefixValues ∘ Prod.snd) = _
    rw [← List.map_map, List.map_snd_zip]
    exact lengths.ge
  | true =>
    simp only [↓reduceIte]
    change (yes.zip no).map (readWire prefixValues ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip]
    exact lengths.le


def emitNots (c : BooleanCircuit) (pins : List Nat) : BooleanCircuit :=
  ⟨c.inputs, c.gates ++ pins.map BooleanGate.not,
    (List.range pins.length).map (c.gates.length + ·)⟩

private theorem evalGates_not (inputs before : Bits) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < before.length) :
    evalGates inputs before (pins.map BooleanGate.not) =
      before ++ pins.map (fun i => !readWire before i) := by
  induction pins generalizing before with
  | nil => simp [evalGates]
  | cons wire rest ih =>
    change evalGates inputs (before ++ [!readWire before wire]) (rest.map BooleanGate.not) = _
    rw [ih]
    · rw [List.append_assoc]
      simp only [List.map_cons, List.singleton_append]
      congr 2
      apply List.map_congr_left
      intro i hi
      rw [readWire_append_lt _ _ _ (bounds i (List.mem_cons_of_mem _ hi))]
    · intro i hi
      exact (bounds i (List.mem_cons_of_mem _ hi)).trans_le (by simp)

private theorem validGates_not (ports position : Nat) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < position) :
    validGates ports position (pins.map BooleanGate.not) = true := by
  induction pins generalizing position with
  | nil => rfl
  | cons wire rest ih =>
    simp only [List.map_cons, validGates, BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bounds wire (List.mem_cons_self ..),
      ih _ (fun i hi => (bounds i (List.mem_cons_of_mem _ hi)).trans (Nat.lt_succ_self _))⟩

theorem emitNots_valid (c : BooleanCircuit) (pins : List Nat) (h : c.valid = true)
    (bounds : ∀ i ∈ pins, i < c.gates.length) : (c.emitNots pins).valid = true := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  constructor
  · change validGates c.inputWidth 0 (c.gates ++ pins.map BooleanGate.not) = true
    rw [validGates_append, h.1, Bool.true_and, Nat.zero_add]
    exact validGates_not _ _ _ bounds
  · simp only [emitNots, List.mem_map, List.mem_range, List.length_append, List.length_map]
    rintro _ ⟨i, hi, rfl⟩
    exact Nat.add_lt_add_left hi _

theorem emitNots_wires (c : BooleanCircuit) (v : Bits) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < c.gates.length) :
    (c.emitNots pins).wires v = c.wires v ++ (pins.map (readWire (c.wires v))).map Bool.not := by
  change evalGates v [] (c.gates ++ pins.map BooleanGate.not) = _
  rw [evalGates_append]
  have eval := evalGates_not v (c.wires v) pins (by simpa only [wires_length] using bounds)
  change evalGates v (c.wires v) (pins.map BooleanGate.not) = _
  rw [eval, List.map_map]
  rfl

theorem emitNots_eval (c : BooleanCircuit) (v : Bits) (pins : List Nat)
    (bounds : ∀ i ∈ pins, i < c.gates.length) :
    (c.emitNots pins).eval v = (pins.map (readWire (c.wires v))).map Bool.not := by
  let tail := (pins.map (readWire (c.wires v))).map Bool.not
  change ((List.range pins.length).map (c.gates.length + ·)).map
    (readWire ((c.emitNots pins).wires v)) = tail
  rw [emitNots_wires _ _ _ bounds, List.map_map, ← wires_length c v]
  have he : readWire (c.wires v ++ tail) ∘ ((c.wires v).length + ·) = readWire tail :=
    funext (readWire_append_add (c.wires v) tail)
  rw [he, show pins.length = tail.length by simp [tail], readRange]

end TFNP.BooleanCircuit
