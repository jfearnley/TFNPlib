import TFNP.Data.Circuit.RationalTrace.Precision

/-!
# Checking a polynomial multiplication-weight bound

A supplied weight vector assigns one value to each circuit gate.
The executable checker verifies the local recurrence and the bound.
The precision theorem then controls the size of the exact arithmetic trace.
-/

namespace TFNP.RationalCircuit

private def checkWeightsAt (full : List Nat) : List Gate → List Nat → Bool
  | [], [] => true
  | g :: gs, w :: ws =>
    w == g.weight (readWeight full) && checkWeightsAt full gs ws
  | _, _ => false

def Circuit.weightLimit (c : Circuit) : Nat :=
  let n := c.gates.length + 1
  n * n

def Circuit.checkWeights (c : Circuit) (weights : List Nat) : Bool :=
  c.valid && weights.all (· ≤ c.weightLimit) && checkWeightsAt weights c.gates weights

def checkWeightsInput (input : Circuit × List Nat) : Bool := input.1.checkWeights input.2

ptime_compile checkWeightsInput

private theorem checkWeightsAt_unique (ports : Nat) (before : List Nat) (gs : List Gate)
    (after : List Nat) (wellFormed : validGates ports before.length gs = true)
    (checked : checkWeightsAt (before ++ after) gs after = true) :
    after = evaluateWeights before gs := by
  induction gs generalizing before after with
  | nil =>
    cases after
    · rfl
    · change false = true at checked
      contradiction
  | cons g gs ih =>
    cases after with
    | nil => change false = true at checked; contradiction
    | cons w ws =>
      simp only [validGates, Bool.and_eq_true] at wellFormed
      simp only [checkWeightsAt, Bool.and_eq_true, beq_iff_eq] at checked
      have earlierWeight (i : Nat) (hi : i < before.length) :
          readWeight (before ++ w :: ws) i = readWeight before i := by
        simp only [readWeight, List.getElem?_append_left hi]
      have heads : g.weight (readWeight (before ++ w :: ws)) = g.weight (readWeight before) := by
        cases g <;> try rfl
        all_goals
          rename_i a b
          have earlier := wellFormed.1
          simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq] at earlier
          simp only [Gate.weight, earlierWeight a earlier.1, earlierWeight b earlier.2]
      have eq := checked.1.trans heads
      have next : validGates ports (before ++ [w]).length gs = true := by
        simpa only [List.length_append, List.length_cons, List.length_nil] using wellFormed.2
      have nextChecked : checkWeightsAt ((before ++ [w]) ++ ws) gs ws = true := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
          List.length_cons, List.length_nil] using checked.2
      have computed := ih (before ++ [w]) ws next nextChecked
      change w :: ws =
        g.weight (readWeight before) :: evaluateWeights (before ++ [g.weight (readWeight before)]) gs
      rw [computed, eq]

@[simp] theorem evaluateWeights_length (before : List Nat) (gs : List Gate) :
    (evaluateWeights before gs).length = gs.length := by
  induction gs generalizing before with
  | nil => rfl
  | cons g gs ih => simp [evaluateWeights, ih]

theorem Circuit.checkedWeights (c : Circuit) (weights : List Nat)
    (h : c.checkWeights weights = true) :
    weights = evaluateWeights [] c.gates ∧
      ∀ i < c.gates.length, readWeight (evaluateWeights [] c.gates) i ≤ c.weightLimit := by
  simp only [Circuit.checkWeights, Circuit.valid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  have same := checkWeightsAt_unique c.inputs.length [] c.gates weights h.1.1.1 h.2
  refine ⟨same, ?_⟩
  intro i hi
  rw [← same]
  have index : i < weights.length := by simpa only [same, evaluateWeights_length]
  simp only [readWeight, List.getElem?_eq_getElem index, Option.getD_some]
  exact h.1.2 _ (List.getElem_mem index)

private theorem evaluateWeights_check (ports : Nat) (before : List Nat) (gates : List Gate)
    (valid : validGates ports before.length gates = true) :
    checkWeightsAt (before ++ evaluateWeights before gates) gates (evaluateWeights before gates) = true := by
  induction gates generalizing before with
  | nil => rfl
  | cons head tail ih =>
    have parts := valid
    simp only [validGates, Bool.and_eq_true] at parts
    let w := head.weight (readWeight before)
    let rest := evaluateWeights (before ++ [w]) tail
    change (head.ready ports before.length = true) ∧ validGates ports (before.length + 1) tail = true at parts
    have more : validGates ports (before ++ [w]).length tail = true := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using parts.2
    have step : checkWeightsAt ((before ++ [w]) ++ rest) tail rest = true := ih _ more
    have stays (i : Nat) (hi : i < before.length) : readWeight (before ++ w :: rest) i = readWeight before i := by
      simp only [readWeight, List.getElem?_append_left hi]
    have same : head.weight (readWeight (before ++ w :: rest)) = w := by
      cases head <;> try rfl
      all_goals
        rename_i a b
        have ready := parts.1
        simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
        simp only [Gate.weight, stays a ready.1, stays b ready.2]
        rfl
    have suffix : checkWeightsAt (before ++ w :: rest) tail rest = true := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using step
    change ((w == head.weight (readWeight (before ++ w :: rest))) &&
      checkWeightsAt (before ++ w :: rest) tail rest) = true
    simp only [same, suffix, beq_self_eq_true, Bool.and_self]

theorem Circuit.checkWeights_evaluated (c : Circuit) (valid : c.valid = true)
    (bounded : ∀ i < c.gates.length, readWeight (evaluateWeights [] c.gates) i ≤ c.weightLimit) :
    c.checkWeights (evaluateWeights [] c.gates) = true := by
  have shape := valid
  simp only [Circuit.valid, Bool.and_eq_true] at shape
  have expected := evaluateWeights_check c.inputs.length [] c.gates shape.1
  simp only [Circuit.checkWeights, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨valid, ?_⟩, expected⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < c.gates.length := by simpa only [evaluateWeights_length] using hi
  simpa only [readWeight, List.getElem?_eq_getElem hi, Option.getD_some] using bounded i hi'

private theorem checkWeightsAt_weight {weights ws : List Nat} {gs : List Gate}
    (h : checkWeightsAt weights gs ws = true) {i : Nat} (hi : i < gs.length) :
    readWeight ws i = gs[i].weight (readWeight weights) := by
  induction gs generalizing i ws with
  | nil => simp at hi
  | cons head rest ih =>
    cases ws with
    | nil => simp [checkWeightsAt] at h
    | cons w ws =>
      simp only [checkWeightsAt, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

theorem Circuit.evaluatedWeight (c : Circuit) (valid : c.valid = true) {i : Nat} (hi : i < c.gates.length) :
    readWeight (evaluateWeights [] c.gates) i = c.gates[i].weight (readWeight (evaluateWeights [] c.gates)) := by
  simp only [Circuit.valid, Bool.and_eq_true] at valid
  exact checkWeightsAt_weight (evaluateWeights_check c.inputs.length [] c.gates valid.1) hi

theorem validGates_ready_at (ports fresh : Nat) (gates : List Gate)
    (valid : validGates ports fresh gates = true) {i : Nat} (hi : i < gates.length) :
    gates[i].ready ports (fresh + i) = true := by
  induction gates generalizing fresh i with
  | nil => simp at hi
  | cons head tail ih =>
    simp only [validGates, Bool.and_eq_true] at valid
    cases i with
    | zero => exact valid.1
    | succ i =>
      have tailValid := ih (fresh + 1) valid.2 (Nat.lt_of_succ_lt_succ hi)
      have addr : fresh + 1 + i = fresh + (i + 1) := by omega
      simpa only [List.getElem_cons_succ, addr] using tailValid

end TFNP.RationalCircuit
