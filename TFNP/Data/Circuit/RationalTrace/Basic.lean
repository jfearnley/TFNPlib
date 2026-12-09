import TFNP.Data.RationalArithmetic

/-!
# Rational circuit traces

Each entry of a trace assigns a reduced rational value to one gate.
The checker compares the entry to the result of its gate operation on
earlier entries. It does a fixed number of integer operations per gate
and can check arithmetic without computing intermediate values globally.

Local trace verification is independent of the syntactic restrictions and
precision bounds used to guarantee short traces for particular problems.
-/

namespace TFNP.RationalCircuit

open PTime.Encoding

inductive Gate where
  | input (port : Nat)
  | constant (value : Rational)
  | add (left right : Nat)
  | sub (left right : Nat)
  | mul (left right : Nat)
  | min (left right : Nat)
  | max (left right : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

structure Circuit where
  inputs : List Unit
  gates : List Gate
  outputs : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

def read (values : List Rational) (index : Nat) : Rational := values[index]?.getD Rational.zero

def Gate.ready (ports position : Nat) : Gate → Bool
  | .input i => i < ports
  | .constant r => r.valid
  | .add a b | .sub a b | .mul a b | .min a b | .max a b => a < position && b < position

def Gate.step (ports values : List Rational) : Gate → Rational
  | .input i => read ports i
  | .constant r => r
  | .add a b => (read values a).addRaw (read values b)
  | .sub a b => (read values a).subRaw (read values b)
  | .mul a b => (read values a).mulRaw (read values b)
  | .min a b =>
    let p := read values a
    let q := read values b
    if p.le q then p else q
  | .max a b =>
    let p := read values a
    let q := read values b
    if p.le q then q else p

def Gate.eval (ports values : Nat → Rat) : Gate → Rat
  | .input i => ports i
  | .constant r => r.toRat
  | .add a b => values a + values b
  | .sub a b => values a - values b
  | .mul a b => values a * values b
  | .min a b => Min.min (values a) (values b)
  | .max a b => Max.max (values a) (values b)

private theorem read_pos (values : List Rational) (hp : ∀ q ∈ values, 0 < q.denominator)
    (i : Nat) : 0 < (read values i).denominator := by
  unfold read
  cases choice : values[i]? with
  | none =>
    rw [Option.getD_none]
    decide
  | some q => exact hp q (List.mem_of_getElem? choice)

theorem Gate.step_correct (ports values : List Rational)
    (portsPos : ∀ q ∈ ports, 0 < q.denominator) (valuesPos : ∀ q ∈ values, 0 < q.denominator)
    {gate : Gate} (ready : gate.ready ports.length values.length = true) :
    0 < (gate.step ports values).denominator ∧
      (gate.step ports values).toRat =
        gate.eval (fun i => (read ports i).toRat) (fun i => (read values i).toRat) := by
  have h := read_pos values valuesPos
  cases gate with
  | input i => exact ⟨read_pos ports portsPos i, rfl⟩
  | constant q => exact ⟨((Rational.valid_iff q).mp ready).1, rfl⟩
  | add a b => exact ⟨Rational.addRaw_pos (h a) (h b), Rational.addRaw_toRat (h a) (h b)⟩
  | sub a b => exact ⟨Rational.subRaw_pos (h a) (h b), Rational.subRaw_toRat (h a) (h b)⟩
  | mul a b => exact ⟨Rational.mulRaw_pos (h a) (h b), Rational.mulRaw_toRat _ _⟩
  | min a b =>
    simp only [Gate.step, Gate.eval]
    split
    · rename_i yes
      exact ⟨h a, (min_eq_left ((Rational.le_iff_of_pos (h a) (h b)).mp yes)).symm⟩
    · rename_i no
      have lt := lt_of_not_ge (fun p => no ((Rational.le_iff_of_pos (h a) (h b)).mpr p))
      exact ⟨h b, (min_eq_right lt.le).symm⟩
  | max a b =>
    simp only [Gate.step, Gate.eval]
    split
    · rename_i yes
      exact ⟨h b, (max_eq_right ((Rational.le_iff_of_pos (h a) (h b)).mp yes)).symm⟩
    · rename_i no
      have lt := lt_of_not_ge (fun p => no ((Rational.le_iff_of_pos (h a) (h b)).mpr p))
      exact ⟨h a, (max_eq_left lt.le).symm⟩

def equalRaw (a b : Rational) : Bool := a.le b && b.le a

theorem equalRaw_iff {a b : Rational} (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    equalRaw a b = true ↔ a.toRat = b.toRat := by
  rw [equalRaw, Bool.and_eq_true, Rational.le_iff_of_pos ha hb, Rational.le_iff_of_pos hb ha]
  exact le_antisymm_iff.symm

def validGates (ports position : Nat) : List Gate → Bool
  | [] => true
  | g :: gs => g.ready ports position && validGates ports (position + 1) gs

def Circuit.valid (c : Circuit) : Bool :=
  validGates c.inputs.length 0 c.gates && c.outputs.all (fun i => i < c.gates.length)

/-- Build the exact reduced trace. Its size depends on the allowed
arithmetic circuit and the input rationals. -/
def evaluateGates (ports before : List Rational) : List Gate → List Rational
  | [] => []
  | g :: gs =>
    let value := (g.step ports before).normalize
    value :: evaluateGates ports (before ++ [value]) gs

def Circuit.evaluate (c : Circuit) (ports : List Rational) : List Rational :=
  evaluateGates ports [] c.gates

@[simp] theorem evaluateGates_length (ports before : List Rational) (gates : List Gate) :
    (evaluateGates ports before gates).length = gates.length := by
  induction gates generalizing before with
  | nil => rfl
  | cons g gs ih => simp [evaluateGates, ih]

def checkGates (ports before : List Rational) : List Gate → List Rational → Bool
  | [], [] => true
  | gate :: rest, z :: later =>
    gate.ready ports.length before.length && z.valid &&
      equalRaw (gate.step ports before) z && checkGates ports (before ++ [z]) rest later
  | _, _ => false

private theorem read_prefix (before rest : List Rational) (i : Nat) (h : i < before.length) :
    read (before ++ rest) i = read before i := by
  simp only [read, List.getElem?_append_left h]

private theorem step_prefix (g : Gate) (ports before rest : List Rational)
    (ready : g.ready ports.length before.length = true) :
    g.step ports (before ++ rest) = g.step ports before := by
  cases g <;> try rfl
  all_goals
    rename_i a b
    simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    simp only [Gate.step, read_prefix before rest a ready.1, read_prefix before rest b ready.2]

/-- Read previously checked entries from the submitted trace by index. -/
def checkGatesAt (ports data : List Rational) (position : Nat) : List Gate → List Rational → Bool
  | [], [] => true
  | g :: gs, q :: qs =>
    g.ready ports.length position && q.valid &&
      equalRaw (g.step ports data) q && checkGatesAt ports data (position + 1) gs qs
  | _, _ => false

private theorem checkGatesAt_eq (ports before : List Rational) (gates : List Gate)
    (rest : List Rational) :
    checkGatesAt ports (before ++ rest) before.length gates rest =
      checkGates ports before gates rest := by
  induction gates generalizing before rest with
  | nil => cases rest <;> rfl
  | cons g gs ih =>
    cases rest with
    | nil => rfl
    | cons q qs =>
      by_cases valid : g.ready ports.length before.length = true
      · have splitData : before ++ q :: qs = (before ++ [q]) ++ qs := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have advance : before.length + 1 = (before ++ [q]).length := by simp
        simp only [checkGatesAt, checkGates, valid, Bool.true_and, step_prefix g ports before _ valid]
        rw [splitData, advance, ih]
      · have stop : g.ready ports.length before.length = false := Bool.eq_false_iff.mpr valid
        simp only [checkGatesAt, checkGates, stop, Bool.false_and]

def checkTrace (c : Circuit) (ports trace : List Rational) : Bool :=
  c.inputs.length == ports.length && ports.all Rational.valid &&
    c.outputs.all (fun i => i < trace.length) && checkGatesAt ports trace 0 c.gates trace

private theorem checkTrace_eq (c : Circuit) (ports trace : List Rational) :
    checkTrace c ports trace =
      (c.inputs.length == ports.length && ports.all Rational.valid &&
        c.outputs.all (fun i => i < trace.length) && checkGates ports [] c.gates trace) := by
  simp only [checkTrace]
  rw [← checkGatesAt_eq ports [] c.gates trace]
  rfl

def TraceInput := Circuit × List Rational × List Rational

def checkInput (input : TraceInput) : Bool := checkTrace input.1 input.2.1 input.2.2

def TraceSteps (ports : List Rational) : List Rational → List Gate → List Rational → Prop
  | _, [], [] => True
  | before, gate :: rest, z :: later =>
    z.toRat = gate.eval (fun i => (read ports i).toRat) (fun i => (read before i).toRat) ∧
      TraceSteps ports (before ++ [z]) rest later
  | _, _, _ => False

theorem checkGates_sound (ports before : List Rational) (gates : List Gate) (trace : List Rational)
    (portsPos : ∀ q ∈ ports, 0 < q.denominator) (beforePos : ∀ q ∈ before, 0 < q.denominator)
    (h : checkGates ports before gates trace = true) :
    TraceSteps ports before gates trace := by
  induction gates generalizing before trace with
  | nil =>
    cases trace
    · trivial
    · change false = true at h
      contradiction
  | cons g gs ih =>
    cases trace with
    | nil => change false = true at h; contradiction
    | cons q qs =>
      simp only [checkGates, Bool.and_eq_true] at h
      have pos := ((Rational.valid_iff q).mp h.1.1.2).1
      obtain ⟨positive, step⟩ := g.step_correct ports before portsPos beforePos h.1.1.1
      have eq := (equalRaw_iff positive pos).mp h.1.2
      have nextPos (z : Rational) (member : z ∈ before ++ [q]) : 0 < z.denominator := by
        rcases List.mem_append.mp member with old | same
        · exact beforePos z old
        · exact (List.mem_singleton.mp same).symm ▸ pos
      exact ⟨eq.symm.trans step, ih _ _ nextPos h.2⟩

theorem checkTrace_sound {c : Circuit} {ports trace : List Rational}
    (h : checkTrace c ports trace = true) : TraceSteps ports [] c.gates trace := by
  simp only [checkTrace_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact checkGates_sound ports [] c.gates trace
    (fun q hq => ((Rational.valid_iff q).mp (h.1.1.2 q hq)).1) (by simp) h.2

theorem checkGates_evaluate (ports before : List Rational) (gates : List Gate)
    (portsPos : ∀ q ∈ ports, 0 < q.denominator) (beforePos : ∀ q ∈ before, 0 < q.denominator)
    (valid : validGates ports.length before.length gates = true) :
    checkGates ports before gates (evaluateGates ports before gates) = true := by
  induction gates generalizing before with
  | nil => rfl
  | cons g gs ih =>
    simp only [validGates, Bool.and_eq_true] at valid
    let raw := g.step ports before
    let q := raw.normalize
    have qValid : q.valid = true := Rational.normalize_valid _
    have pos := ((Rational.valid_iff q).mp qValid).1
    have eq : equalRaw raw q = true :=
      (equalRaw_iff (g.step_correct ports before portsPos beforePos valid.1).1 pos).mpr
        (Rational.normalize_toRat raw).symm
    have tailValid : validGates ports.length (before ++ [q]).length gs = true := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using valid.2
    have nextPos (z : Rational) (member : z ∈ before ++ [q]) : 0 < z.denominator := by
      rcases List.mem_append.mp member with old | same
      · exact beforePos z old
      · exact (List.mem_singleton.mp same).symm ▸ pos
    have tail := ih (before ++ [q]) nextPos tailValid
    change (g.ready ports.length before.length && q.valid && equalRaw raw q &&
      checkGates ports (before ++ [q]) gs (evaluateGates ports (before ++ [q]) gs)) = true
    simp [valid.1, qValid, eq, tail]

theorem checkTrace_evaluate (c : Circuit) (ports : List Rational)
    (valid : c.valid = true) (width : c.inputs.length = ports.length)
    (validInputs : ports.all Rational.valid = true) :
    checkTrace c ports (c.evaluate ports) = true := by
  simp only [Circuit.valid, Bool.and_eq_true] at valid
  have portPos (q : Rational) (hq : q ∈ ports) : 0 < q.denominator :=
    ((Rational.valid_iff q).mp (List.all_eq_true.mp validInputs q hq)).1
  have reads : validGates ports.length ([] : List Rational).length c.gates = true := by
    simpa only [List.length_nil, ← width] using valid.1
  have eval := checkGates_evaluate ports [] c.gates portPos (by simp) reads
  simp [checkTrace_eq, Circuit.evaluate, width, validInputs, valid.2, eval]

private theorem rational_eq_of_valid {a b : Rational} (av : a.valid = true)
    (bv : b.valid = true) (eq : a.toRat = b.toRat) : a = b := by
  obtain ⟨an, ad⟩ := Rational.fields_of_valid a av
  obtain ⟨bn, bd⟩ := Rational.fields_of_valid b bv
  have numerator := an.symm.trans ((congrArg Rat.num eq).trans bn)
  have denominator := ad.symm.trans ((congrArg Rat.den eq).trans bd)
  cases a
  cases b
  simp only [Rational.mk.injEq]
  exact ⟨numerator, denominator⟩

theorem checkGates_unique (ports before : List Rational) (gates : List Gate) (trace : List Rational)
    (portsPos : ∀ q ∈ ports, 0 < q.denominator) (beforePos : ∀ q ∈ before, 0 < q.denominator)
    (input : checkGates ports before gates trace = true) :
    trace = evaluateGates ports before gates := by
  induction gates generalizing before trace with
  | nil =>
    cases trace
    · rfl
    · change false = true at input
      contradiction
  | cons g gs ih =>
    cases trace with
    | nil => change false = true at input; contradiction
    | cons z zs =>
      simp only [checkGates, Bool.and_eq_true] at input
      let raw := g.step ports before
      have zPos := ((Rational.valid_iff z).mp input.1.1.2).1
      have rawPos := (g.step_correct ports before portsPos beforePos input.1.1.1).1
      have sameValue := (equalRaw_iff rawPos zPos).mp input.1.2
      have canonical : z = raw.normalize :=
        rational_eq_of_valid input.1.1.2 (Rational.normalize_valid _)
          (sameValue.symm.trans (Rational.normalize_toRat raw).symm)
      have nextPos (q : Rational) (member : q ∈ before ++ [z]) : 0 < q.denominator := by
        rcases List.mem_append.mp member with old | new
        · exact beforePos q old
        · exact (List.mem_singleton.mp new).symm ▸ zPos
      have tail := ih (before ++ [z]) zs nextPos input.2
      change z :: zs = raw.normalize :: evaluateGates ports (before ++ [raw.normalize]) gs
      rw [tail, canonical]

theorem checkTrace_unique {c : Circuit} {ports trace : List Rational}
    (h : checkTrace c ports trace = true) : trace = c.evaluate ports := by
  simp only [checkTrace_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact checkGates_unique ports [] c.gates trace
    (fun q hq => ((Rational.valid_iff q).mp (h.1.1.2 q hq)).1) (by simp) h.2

end TFNP.RationalCircuit
