import TFNP.Reductions.StrongSpernerToPureCircuit.LabelGadgets

/-!
# Lowering a Boolean labeling gate to PureCircuit

Each gate gets a consecutive block with its result at the last wire.
Constants share one pair of wires derived from a pure input. Equality of
lists folds the bit comparisons into one conjunction. Its result is false
if the list lengths differ.
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit

namespace LabelBlock

def falsePin (fresh : Nat) : Nat := fresh + 9
def truePin (fresh : Nat) : Nat := fresh + 12
def constantWidth : Nat := 13

/-- Allocate zero and one using a seed that will be pure on the columns
where the Boolean labeling circuit is required to be correct. -/
def constants (seed fresh : Nat) : LabelBlock :=
  let n := negate seed fresh
  let f := nor seed n.output n.next
  n.append (f.append (negate f.output f.next))

theorem constants_next (seed fresh : Nat) : (constants seed fresh).next = fresh + constantWidth := rfl

theorem constants_wiring {seed fresh : Nat} (ready : seed < fresh) : Wiring fresh (constants seed fresh) := by
  have a := negate_wiring ready
  have b := nor_wiring (ready.trans_le a.advances) a.outputBound
  exact a.append (b.append (negate_wiring b.outputBound))

theorem constants_correct (values : List Value) (seed fresh : Nat) (v : Bool)
    (input : Gate.read values seed = signValue v)
    (accepted : ∀ g ∈ (constants seed fresh).gates, g.accepts values = true) :
    Gate.read values (falsePin fresh) = .zero ∧ Gate.read values (truePin fresh) = .one := by
  let n := negate seed fresh
  let f := nor seed n.output n.next
  have flip := negate_correct values seed fresh v input (fun g hg => accepted g (List.mem_append_left _ hg))
  have zero := nor_correct values seed n.output n.next v (!v) input flip
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have one := negate_correct values f.output f.next (!(v || !v)) zero
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ hg)))
  have z : (!(v || !v)) = false := by cases v <;> decide
  rw [z] at zero one
  exact ⟨zero, one⟩

private def pairWidth : Nat := 41

private def equalPairs (fresh acc : Nat) : List (Nat × Nat) → LabelBlock
  | [] => copy acc fresh
  | (a, b) :: rest =>
    let e := equalBit a b fresh
    let next := band acc e.output e.next
    e.append (next.append (equalPairs (fresh + pairWidth) (fresh + (pairWidth - 1)) rest))

private theorem pair_next (a b acc fresh : Nat) :
    (band acc (equalBit a b fresh).output (equalBit a b fresh).next).next = fresh + pairWidth := rfl

private theorem pair_output (a b acc fresh : Nat) :
    (band acc (equalBit a b fresh).output (equalBit a b fresh).next).output = fresh + (pairWidth - 1) := rfl

private theorem equalPairs_next (pairs : List (Nat × Nat)) (fresh acc : Nat) :
    (equalPairs fresh acc pairs).next = fresh + (pairWidth * pairs.length + 6) := by
  induction pairs generalizing fresh acc with
  | nil => simp [equalPairs, copy]
  | cons pair pairs ih =>
    rcases pair with ⟨a, b⟩
    simp only [equalPairs, append, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem equalPairs_output (pairs : List (Nat × Nat)) (fresh acc : Nat) :
    (equalPairs fresh acc pairs).output = (equalPairs fresh acc pairs).next - 1 := by
  induction pairs generalizing fresh acc with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    exact ih _ _

private theorem equalPairs_wiring (pairs : List (Nat × Nat)) {fresh acc : Nat}
    (accReady : acc < fresh) (ready : ∀ p ∈ pairs, p.1 < fresh ∧ p.2 < fresh) :
    Wiring fresh (equalPairs fresh acc pairs) := by
  induction pairs generalizing fresh acc with
  | nil => exact copy_wiring accReady
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    have ab := ready (a, b) (List.mem_cons_self ..)
    have check := equalBit_wiring ab.1 ab.2
    have join := band_wiring (accReady.trans_le check.advances) check.outputBound
    have next : fresh ≤ fresh + pairWidth := Nat.le_add_right ..
    have seed : fresh + (pairWidth - 1) < fresh + pairWidth := by simp [pairWidth]
    have tail := ih seed (fun p hp =>
      let own := ready p (List.mem_cons_of_mem _ hp)
      ⟨own.1.trans_le next, own.2.trans_le next⟩)
    rw [← pair_next a b acc fresh] at tail
    exact check.append (join.append tail)

private def readBit (values : List Value) (wire : Nat) : Bool := Gate.read values wire == .one

private theorem readBit_correct (values : List Value) (wire : Nat) (pure : Gate.read values wire ≠ .indeterminate) :
    Gate.read values wire = signValue (readBit values wire) := by
  unfold readBit
  generalize hv : Gate.read values wire = v at pure ⊢
  cases v with
  | zero => rfl
  | one => rfl
  | indeterminate => exact (pure rfl).elim

private theorem readBit_known (values : List Value) (wire : Nat) (b : Bool)
    (known : Gate.read values wire = signValue b) : readBit values wire = b := by
  unfold readBit
  rw [known]
  cases b <;> rfl

private theorem equalPairs_correct (pairs : List (Nat × Nat)) (values : List Value) (fresh acc : Nat)
    (start : Bool) (seed : Gate.read values acc = signValue start)
    (pure : ∀ p ∈ pairs, Gate.read values p.1 ≠ .indeterminate ∧ Gate.read values p.2 ≠ .indeterminate)
    (accepted : ∀ g ∈ (equalPairs fresh acc pairs).gates, g.accepts values = true) :
    Gate.read values (equalPairs fresh acc pairs).output =
      signValue (start && pairs.all (fun p => readBit values p.1 == readBit values p.2)) := by
  induction pairs generalizing fresh acc start with
  | nil => simpa only [equalPairs, List.all_nil, Bool.and_true] using copy_correct values acc fresh start seed accepted
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    let eq := equalBit a b fresh
    let join := band acc eq.output eq.next
    let agrees := readBit values a == readBit values b
    have pureHead := pure (a, b) (List.mem_cons_self ..)
    have same := equalBit_correct values a b fresh _ _ (readBit_correct values a pureHead.1)
      (readBit_correct values b pureHead.2) (fun g hg => accepted g (List.mem_append_left _ hg))
    have accumulator := band_correct values acc eq.output eq.next start agrees seed same
      (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
    have tail := ih (fresh + pairWidth) (fresh + (pairWidth - 1)) (start && agrees)
      accumulator (fun p hp => pure p (List.mem_cons_of_mem _ hp))
      (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ hg)))
    change Gate.read values (equalPairs (fresh + pairWidth) (fresh + (pairWidth - 1)) rest).output = _
    simpa only [List.all_cons, agrees, Bool.and_assoc] using tail

def pinAt (pins : List Nat) (i : Nat) : Nat := pins[i]?.getD 0

/-- Number of fresh target wires allocated by one source Boolean gate. -/
def gateWidth : BooleanGate → Nat
  | .input _ | .const _ => 6
  | .not _ => 3
  | .and _ _ => 13
  | .or _ _ => 10
  | .equal left right => if left.length == right.length then pairWidth * left.length + 6 else 6
  | .select _ _ _ => 39

def lowerGate (inputs wires : List Nat) (constantStart fresh : Nat) : BooleanGate → LabelBlock
  | .input p => copy (pinAt inputs p) fresh
  | .const b => copy (if b then truePin constantStart else falsePin constantStart) fresh
  | .not a => negate (pinAt wires a) fresh
  | .and a b => band (pinAt wires a) (pinAt wires b) fresh
  | .or a b => bor (pinAt wires a) (pinAt wires b) fresh
  | .equal left right =>
    if left.length == right.length then
      equalPairs fresh (truePin constantStart) ((left.zip right).map fun p => (pinAt wires p.1, pinAt wires p.2))
    else copy (falsePin constantStart) fresh
  | .select c a b => select (pinAt wires c) (pinAt wires a) (pinAt wires b) fresh

theorem lowerGate_next (inputs wires : List Nat) (constantStart fresh : Nat) (g : BooleanGate) :
    (lowerGate inputs wires constantStart fresh g).next = fresh + gateWidth g := by
  cases g with
  | equal left right =>
    simp only [lowerGate, gateWidth]
    split
    · rename_i same
      rw [equalPairs_next, List.length_map, List.length_zip, min_eq_left (beq_iff_eq.mp same).le]
    · rfl
  | input | const | not | and | or | select => rfl

theorem lowerGate_output (inputs wires : List Nat) (constantStart fresh : Nat) (g : BooleanGate) :
    (lowerGate inputs wires constantStart fresh g).output = (lowerGate inputs wires constantStart fresh g).next - 1 := by
  cases g with
  | equal left right =>
    simp only [lowerGate]
    split
    · exact equalPairs_output _ _ _
    · rfl
  | input | const | not | and | or | select => rfl

private theorem falsePin_ready {constantStart fresh : Nat} (space : constantStart + constantWidth ≤ fresh) :
    falsePin constantStart < fresh := by unfold falsePin constantWidth at *; omega

private theorem truePin_ready {constantStart fresh : Nat} (space : constantStart + constantWidth ≤ fresh) :
    truePin constantStart < fresh := by unfold truePin constantWidth at *; omega

theorem lowerGate_wiring (inputs wires : List Nat) (constantStart fresh position : Nat) (g : BooleanGate)
    (ports : ∀ i < inputs.length, pinAt inputs i < fresh) (earlier : ∀ i < position, pinAt wires i < fresh)
    (space : constantStart + constantWidth ≤ fresh) (ready : g.ready inputs.length position = true) :
    Wiring fresh (lowerGate inputs wires constantStart fresh g) := by
  cases g with
  | input i => exact copy_wiring (ports i (by simpa [BooleanGate.ready] using ready))
  | const b =>
    cases b
    · exact copy_wiring (falsePin_ready space)
    · exact copy_wiring (truePin_ready space)
  | not a => exact negate_wiring (earlier a (by simpa [BooleanGate.ready] using ready))
  | and a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact band_wiring (earlier a ready.1) (earlier b ready.2)
  | or a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact bor_wiring (earlier a ready.1) (earlier b ready.2)
  | select c a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact select_wiring (earlier c ready.1.1) (earlier a ready.1.2) (earlier b ready.2)
  | equal left right =>
    simp only [lowerGate]
    split
    · simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ready
      apply equalPairs_wiring _ (truePin_ready space)
      intro p hp
      obtain ⟨⟨a, b⟩, inZip, rfl⟩ := List.mem_map.mp hp
      exact ⟨earlier a (ready.1 _ (List.of_mem_zip inZip).1), earlier b (ready.2 _ (List.of_mem_zip inZip).2)⟩
    · exact copy_wiring (falsePin_ready space)

private theorem bool_maps_equal (left right : List Nat) (read : Nat → Bool) (same : left.length = right.length) :
    (left.map read == right.map read) = (left.zip right).all (fun p => read p.1 == read p.2) := by
  induction left generalizing right with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp same.symm
    subst right
    rfl
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      change (read a == read b && (left.map read == right.map read)) =
        (read a == read b && (left.zip right).all (fun p => read p.1 == read p.2))
      rw [ih right (by simpa using same)]

theorem lowerGate_correct (inputs wires : List Nat) (constantStart fresh position : Nat) (g : BooleanGate)
    (values : List Value) (portBits wireBits : Bits)
    (ports : ∀ i < inputs.length, Gate.read values (pinAt inputs i) = signValue (portBits[i]?.getD false))
    (earlier : ∀ i < position, Gate.read values (pinAt wires i) = signValue (wireBits[i]?.getD false))
    (zero : Gate.read values (falsePin constantStart) = .zero)
    (one : Gate.read values (truePin constantStart) = .one)
    (ready : g.ready inputs.length position = true)
    (accepted : ∀ h ∈ (lowerGate inputs wires constantStart fresh g).gates, h.accepts values = true) :
    Gate.read values (lowerGate inputs wires constantStart fresh g).output = signValue (g.eval portBits wireBits) := by
  cases g with
  | input i => exact copy_correct values _ fresh _ (ports i (by simpa [BooleanGate.ready] using ready)) accepted
  | const b =>
    cases b
    · exact copy_correct values _ fresh false zero accepted
    · exact copy_correct values _ fresh true one accepted
  | not a => exact negate_correct values _ fresh _ (earlier a (by simpa [BooleanGate.ready] using ready)) accepted
  | and a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact band_correct values _ _ fresh _ _ (earlier a ready.1) (earlier b ready.2) accepted
  | or a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact bor_correct values _ _ fresh _ _ (earlier a ready.1) (earlier b ready.2) accepted
  | select c a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    exact select_correct values _ _ _ fresh _ _ _ (earlier c ready.1.1) (earlier a ready.1.2)
      (earlier b ready.2) accepted
  | equal left right =>
    let read (i : Nat) := wireBits[i]?.getD false
    change Gate.read values (lowerGate inputs wires constantStart fresh (.equal left right)).output =
      signValue (left.map read == right.map read)
    by_cases shape : left.length = right.length
    · simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ready
      let pairs := (left.zip right).map fun p => (pinAt wires p.1, pinAt wires p.2)
      have pure (p : Nat × Nat) (hp : p ∈ pairs) :
          Gate.read values p.1 ≠ .indeterminate ∧ Gate.read values p.2 ≠ .indeterminate := by
        obtain ⟨⟨a, b⟩, mem, rfl⟩ := List.mem_map.mp hp
        have both := List.of_mem_zip mem
        have x := earlier a (ready.1 a both.1)
        have y := earlier b (ready.2 b both.2)
        change Gate.read values (pinAt wires a) ≠ .indeterminate ∧
          Gate.read values (pinAt wires b) ≠ .indeterminate
        rw [x, y]
        have pureBit (b : Bool) : signValue b ≠ .indeterminate := by cases b <;> decide
        exact ⟨pureBit _, pureBit _⟩
      have eq := equalPairs_correct pairs values fresh (truePin constantStart) true one pure (by
        simpa only [lowerGate, beq_iff_eq.mpr shape, ↓reduceIte, pairs] using accepted)
      rw [Bool.true_and] at eq
      have outcome : pairs.all (fun p => readBit values p.1 == readBit values p.2) =
          (left.zip right).all (fun p => read p.1 == read p.2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [pairs, List.all_map, List.all_eq_true, Function.comp_def]
        have same (p : Nat × Nat) (hp : p ∈ left.zip right) :
            (readBit values (pinAt wires p.1) == readBit values (pinAt wires p.2)) = (read p.1 == read p.2) := by
          obtain ⟨a, b⟩ := p
          have both := List.of_mem_zip hp
          rw [readBit_known _ _ _ (earlier a (ready.1 _ both.1)),
            readBit_known _ _ _ (earlier b (ready.2 _ both.2))]
        exact ⟨fun h p hp => same p hp ▸ h p hp, fun h p hp => (same p hp).symm ▸ h p hp⟩
      rw [outcome, ← bool_maps_equal left right read shape] at eq
      simpa only [lowerGate, beq_iff_eq.mpr shape, ↓reduceIte, pairs] using eq
    · have different : (left.map read == right.map read) = false := by
        cases b : left.map read == right.map read
        · rfl
        · have l := congrArg List.length (beq_iff_eq.mp b)
          simp only [List.length_map] at l
          exact (shape l).elim
      have no : (left.length == right.length) = false := by simpa using shape
      have result := copy_correct values (falsePin constantStart) fresh false zero (by
        simpa only [lowerGate, no, Bool.false_eq_true, ↓reduceIte] using accepted)
      simpa only [lowerGate, no, Bool.false_eq_true, ↓reduceIte, different] using result

end LabelBlock
end TFNP.StrongSpernerToPureCircuit
