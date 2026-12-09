import TFNP.Data.Circuit.RationalTrace.Basic

/-!
# Composing blocks of rational gates

Append blocks at consecutive wire addresses. A block of fixed width can
also be selected from an indexed family without rebuilding its neighbors.
-/

namespace TFNP.RationalCircuit

/-- A stage is evaluated when every emitted gate has its local value.
For an acyclic circuit these equations come from its checked trace. -/
def Evaluated (ports values : Nat → Rat) (fresh : Nat) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), values (fresh + i) = gates[i].eval ports values

theorem Evaluated.append {ports values : Nat → Rat} {fresh : Nat} {before after : List Gate}
    (h : Evaluated ports values fresh (before ++ after)) :
    Evaluated ports values fresh before ∧ Evaluated ports values (fresh + before.length) after := by
  constructor
  · intro i hi
    have bound : i < (before ++ after).length := by simp only [List.length_append]; omega
    simpa only [List.getElem_append_left hi] using h i bound
  · intro i hi
    have bound : before.length + i < (before ++ after).length := by simp only [List.length_append]; omega
    have eq := h (before.length + i) bound
    rw [List.getElem_append_right (Nat.le_add_right ..)] at eq
    simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using eq

theorem validGates_append (ports fresh : Nat) (before after : List Gate) :
    validGates ports fresh (before ++ after) =
      (validGates ports fresh before && validGates ports (fresh + before.length) after) := by
  induction before generalizing fresh with
  | nil => simp [validGates]
  | cons g before ih =>
    simp only [List.cons_append, validGates, ih (fresh + 1), List.length_cons, Bool.and_assoc]
    rw [show fresh + 1 + before.length = fresh + (before.length + 1) by omega]

theorem Evaluated.rangeBlocks {ports values : Nat → Rat} {base stride first count : Nat}
    {blocks : Nat → List Gate} (length : ∀ i, (blocks i).length = stride)
    (h : Evaluated ports values (base + stride * first) ((List.range' first count).flatMap blocks)) :
    ∀ i ∈ List.range' first count, Evaluated ports values (base + stride * i) (blocks i) := by
  induction count generalizing first with
  | zero => simp
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons] at h
    obtain ⟨head, tail⟩ := h.append
    intro i hi
    rcases List.mem_cons.mp hi with eq | later
    · subst i
      exact head
    · rw [length first, Nat.add_assoc, ← Nat.mul_succ] at tail
      exact ih tail i later

theorem validGates_rangeBlocks {ports base stride first count : Nat} {blocks : Nat → List Gate}
    (length : ∀ i, (blocks i).length = stride)
    (wellFormed : ∀ i ∈ List.range' first count, validGates ports (base + stride * i) (blocks i) = true) :
    validGates ports (base + stride * first) ((List.range' first count).flatMap blocks) = true := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons, validGates_append, Bool.and_eq_true, length first, Nat.add_assoc,
      ← Nat.mul_succ]
    exact ⟨wellFormed first (List.mem_cons_self ..), ih (fun i hi => wellFormed i (List.mem_cons_of_mem _ hi))⟩

theorem rangeBlocks_read {blocks : Nat → List Gate} {stride : Nat} (length : ∀ i, (blocks i).length = stride)
    (start count i j : Nat) (inside : i < count) (offset : j < stride) :
    ((List.range' start count).flatMap blocks)[stride * i + j]? = (blocks (start + i))[j]? := by
  induction i generalizing start count with
  | zero =>
    cases count with
    | zero => omega
    | succ count =>
      have h : j < (blocks start).length := length start |>.symm ▸ offset
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.range'_succ, List.flatMap_cons,
        List.getElem?_append_left h]
  | succ i ih =>
    cases count with
    | zero => omega
    | succ count =>
      rw [List.range'_succ, List.flatMap_cons, List.getElem?_append_right (by rw [length, Nat.mul_succ]; omega),
        length, Nat.mul_succ]
      rw [show stride * i + stride + j - stride = stride * i + j by omega,
        ih (start + 1) count (by omega), show start + 1 + i = start + (i + 1) by omega]

private theorem Gate.eval_before_suffix (g : Gate) (ports before suffix : List Rational)
    (ready : g.ready ports.length before.length = true) :
    g.eval (fun i => (read ports i).toRat) (fun i => (read (before ++ suffix) i).toRat) =
      g.eval (fun i => (read ports i).toRat) (fun i => (read before i).toRat) := by
  have prior (i : Nat) (hi : i < before.length) : read (before ++ suffix) i = read before i := by
    simp only [read, List.getElem?_append_left hi]
  cases g <;> try rfl
  all_goals
    rename_i a b
    simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    simp only [Gate.eval, prior a ready.1, prior b ready.2]

theorem TraceSteps.evaluated {ports before trace : List Rational} {gates : List Gate}
    (steps : TraceSteps ports before gates trace) (valid : validGates ports.length before.length gates = true) :
    Evaluated (fun i => (read ports i).toRat) (fun i => (read (before ++ trace) i).toRat) before.length gates := by
  induction gates generalizing before trace with
  | nil => intro i hi; simp at hi
  | cons g gates ih =>
    cases trace with
    | nil => exact False.elim steps
    | cons value tail =>
      simp only [TraceSteps] at steps
      simp only [validGates, Bool.and_eq_true] at valid
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero, Gate.eval_before_suffix g ports before _ valid.1]
        have atHead : read (before ++ value :: tail) before.length = value := by
          simp only [read, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
        rw [atHead]
        exact steps.1
      | succ i =>
        have validTail : validGates ports.length (before ++ [value]).length gates = true := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact valid.2
        have result := ih steps.2 validTail i (Nat.lt_of_succ_lt_succ hi)
        have address : before.length + 1 + i = before.length + (i + 1) := by omega
        simpa only [List.length_append, List.length_cons, List.length_nil, address, List.append_assoc,
          List.cons_append, List.nil_append, List.getElem_cons_succ] using result

theorem Circuit.evaluated (c : Circuit) (ports : List Rational) (valid : c.valid = true)
    (width : c.inputs.length = ports.length) (portValues : ports.all Rational.valid = true) :
    Evaluated (fun i => (read ports i).toRat) (fun i => (read (c.evaluate ports) i).toRat) 0 c.gates := by
  have proof := checkTrace_sound (checkTrace_evaluate c ports valid width portValues)
  simp only [Circuit.valid, Bool.and_eq_true, width] at valid
  simpa only [List.length_nil, List.nil_append] using proof.evaluated valid.1

/-- The wire is produced by a rational literal gate in this block. -/
def LiteralAt (fresh : Nat) (gates : List Gate) (wire : Nat) : Prop :=
  ∃ q : Rational, fresh ≤ wire ∧ gates[wire - fresh]? = some (.constant q)

/-- Every multiplication uses a rational literal produced inside the block. -/
def LinearBlock (fresh : Nat) (gates : List Gate) : Prop :=
  ∀ a b, Gate.mul a b ∈ gates → LiteralAt fresh gates a ∨ LiteralAt fresh gates b

private theorem LiteralAt.append_left {fresh wire : Nat} {before after : List Gate}
    (literal : LiteralAt fresh before wire) : LiteralAt fresh (before ++ after) wire := by
  obtain ⟨q, starts, atWire⟩ := literal
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp atWire
  exact ⟨q, starts, by rwa [List.getElem?_append_left inside]⟩

private theorem LiteralAt.append_right {fresh wire : Nat} {before after : List Gate}
    (literal : LiteralAt (fresh + before.length) after wire) : LiteralAt fresh (before ++ after) wire := by
  obtain ⟨q, starts, atWire⟩ := literal
  refine ⟨q, by omega, ?_⟩
  rw [List.getElem?_append_right (show before.length ≤ wire - fresh by omega)]
  rwa [show wire - fresh - before.length = wire - (fresh + before.length) by omega]

theorem LinearBlock.append {fresh : Nat} {before after : List Gate}
    (first : LinearBlock fresh before) (second : LinearBlock (fresh + before.length) after) :
    LinearBlock fresh (before ++ after) := by
  intro a b member
  rcases List.mem_append.mp member with early | late
  · exact (first a b early).imp LiteralAt.append_left LiteralAt.append_left
  · exact (second a b late).imp LiteralAt.append_right LiteralAt.append_right

theorem LinearBlock.rangeBlocks {base stride first count : Nat} {blocks : Nat → List Gate}
    (length : ∀ i, (blocks i).length = stride)
    (linear : ∀ i ∈ List.range' first count, LinearBlock (base + stride * i) (blocks i)) :
    LinearBlock (base + stride * first) ((List.range' first count).flatMap blocks) := by
  induction count generalizing first with
  | zero => intro a b h; simp at h
  | succ count ih =>
    rw [List.range'_succ, List.flatMap_cons]
    have firstBlock := linear first (List.mem_cons_self ..)
    have tail := ih (fun i hi => linear i (List.mem_cons_of_mem _ hi))
    have contiguous : base + stride * (first + 1) = base + stride * first + (blocks first).length := by
      rw [length first, Nat.mul_succ, Nat.add_assoc]
    rw [contiguous] at tail
    exact firstBlock.append tail

end TFNP.RationalCircuit
