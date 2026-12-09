import TFNP.Data.Circuit.Unsigned
import TFNP.Data.Circuit.Parallel

/-! # Fixed-width unsigned comparisons -/

namespace TFNP.BooleanCircuit

open LocalOpt (unsigned)

private def finishComparison (c : BooleanCircuit) (a b : Nat) : BooleanCircuit :=
  let i := c.gates.length
  let t := (c.emit (.and b (i - 1))).emit (.or b (i - 1))
  t.emit (.select a i (i + 1))

private def lessBlock (start : Nat) (pins : List (Nat × Nat)) : List BooleanGate :=
  (pins.reverse.zip (List.range pins.length)).flatMap fun ((a, b), k) =>
    let i := start + 3 * k
    [.and b (i - 1), .or b (i - 1), .select a i (i + 1)]

private theorem lessBlock_cons (start a b : Nat) (pins : List (Nat × Nat)) :
    lessBlock start ((a, b) :: pins) = lessBlock start pins ++
      [.and b (start + 3 * pins.length - 1), .or b (start + 3 * pins.length - 1),
        .select a (start + 3 * pins.length) (start + 3 * pins.length + 1)] := by
  unfold lessBlock
  rw [List.reverse_cons, List.length_cons, List.range_succ, List.zip_append]
  · rw [List.flatMap_append]
    rfl
  · simp

private theorem lessBlock_length (start : Nat) (pins : List (Nat × Nat)) :
    (lessBlock start pins).length = 3 * pins.length := by
  induction pins with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    rw [lessBlock_cons, List.length_append, ih]
    simp [Nat.mul_add]

/-- Append a wire computing the lexicographic comparison of equal-length
vectors. The result is the last wire of the extended circuit. -/
def emitLess (c : BooleanCircuit) (pins : List (Nat × Nat)) : BooleanCircuit :=
  { c with gates := c.gates ++ .const false :: lessBlock (c.gates.length + 1) pins }

private theorem emitLess_cons (c : BooleanCircuit) (a b : Nat) (rest : List (Nat × Nat)) :
    c.emitLess ((a, b) :: rest) = finishComparison (c.emitLess rest) a b := by
  have size : (c.emitLess rest).gates.length = c.gates.length + 1 + 3 * rest.length := by
    simp [emitLess, lessBlock_length, Nat.add_assoc, Nat.add_comm]
  change BooleanCircuit.mk c.inputs _ c.outputs = BooleanCircuit.mk c.inputs _ c.outputs
  apply congrArg (fun (gates : List BooleanGate) => BooleanCircuit.mk c.inputs gates c.outputs)
  change (c.gates ++ .const false :: lessBlock (c.gates.length + 1) ((a, b) :: rest)) =
    ((((c.emitLess rest).gates ++ [BooleanGate.and b ((c.emitLess rest).gates.length - 1)]) ++
      [BooleanGate.or b ((c.emitLess rest).gates.length - 1)]) ++
      [BooleanGate.select a (c.emitLess rest).gates.length ((c.emitLess rest).gates.length + 1)])
  rw [lessBlock_cons, size]
  simp only [emitLess, List.append_assoc, List.cons_append, List.nil_append]

private def cmp (a b : Bool) (rest : Bool) : Bool :=
  if a then b && rest else b || rest

private theorem cmp_unsigned (a b : Bool) {v w : Bits} (width : v.length = w.length) :
    cmp a b (decide (unsigned v < unsigned w)) =
      decide (unsigned (a :: v) < unsigned (b :: w)) := by
  have vBound := LocalOpt.unsigned_lt_pow v
  have wBound := LocalOpt.unsigned_lt_pow w
  rw [width] at vBound
  cases a <;> cases b <;> simp [cmp, width] <;> omega

private theorem finish_size (c : BooleanCircuit) (a b : Nat) :
    (finishComparison c a b).gates.length = c.gates.length + 3 := by
  simp [finishComparison, emit]

private theorem finish_wires (c : BooleanCircuit) (a b : Nat) (v : Bits)
    (ha : a < c.gates.length) (hb : b < c.gates.length) :
    let data := c.wires v
    let prior := readWire data (c.gates.length - 1)
    let bit := readWire data b
    (finishComparison c a b).wires v =
      data ++ [bit && prior, bit || prior, cmp (readWire data a) bit prior] := by
  let data := c.wires v
  let n := c.gates.length
  let prior := readWire data (n - 1)
  let bit := readWire data b
  have same : data.length = n := wires_length c v
  have before (k : Nat) (h : k < n) (tail : Bits) :
      readWire (data ++ tail) k = readWire data k := readWire_append_lt _ _ _ (by omega)
  have hprior : n - 1 < n := by omega
  have first : (c.emit (.and b (n - 1))).wires v = data ++ [bit && prior] := by
    rw [wires_emit]
    rfl
  have second : ((c.emit (.and b (n - 1))).emit (.or b (n - 1))).wires v =
      data ++ [bit && prior, bit || prior] := by
    rw [wires_emit, first]
    change (data ++ [_]) ++ [readWire (data ++ [_]) b || readWire (data ++ [_]) (n - 1)] = _
    rw [before b hb, before _ hprior, List.append_assoc]
    rfl
  let tail := [bit && prior, bit || prior]
  have left : readWire (data ++ tail) n = (bit && prior) := by
    rw [← same]
    have h := readWire_append_add data tail 0
    simpa only [Nat.add_zero] using h.trans (show readWire tail 0 = (bit && prior) from rfl)
  have right : readWire (data ++ tail) (n + 1) = (bit || prior) := by
    rw [← same, readWire_append_add]
    rfl
  unfold finishComparison
  rw [wires_emit, second]
  change (data ++ tail) ++ [if readWire (data ++ tail) a then readWire (data ++ tail) n
    else readWire (data ++ tail) (n + 1)] = _
  rw [before a ha, left, right, List.append_assoc]
  rfl

theorem emitLess_correct (c : BooleanCircuit) (left right : List Nat) (v : Bits)
    (valid : c.valid = true) (width : left.length = right.length)
    (hLeft : ∀ i ∈ left, i < c.gates.length)
    (hRight : ∀ i ∈ right, i < c.gates.length) :
    let out := c.emitLess (left.zip right)
    out.valid = true ∧ c.gates.length < out.gates.length ∧
      (∃ tail, out.wires v = c.wires v ++ tail) ∧
      readWire (out.wires v) (out.gates.length - 1) =
        decide (unsigned (left.map (readWire (c.wires v))) <
          unsigned (right.map (readWire (c.wires v)))) := by
  induction left generalizing right with
  | nil =>
    have h : right = [] := List.length_eq_zero_iff.mp width.symm
    subst right
    refine ⟨emit_valid _ _ valid rfl, ?_, ⟨[false], ?_⟩, ?_⟩
    · simp [emitLess]
    · change (c.emit (.const false)).wires v = c.wires v ++ [false]
      rw [wires_emit]
      rfl
    · change readWire ((c.emit (.const false)).wires v) ((c.emit (.const false)).gates.length - 1) = false
      simpa only [emit, List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, BooleanGate.eval] using
        read_emit_last c (.const false) v
  | cons a l ih =>
    cases right with
    | nil => simp at width
    | cons b r =>
      have restWidth := Nat.succ.inj width
      have hL : ∀ i ∈ l, i < c.gates.length := fun i h => hLeft i (.tail _ h)
      have hR : ∀ i ∈ r, i < c.gates.length := fun i h => hRight i (.tail _ h)
      obtain ⟨restValid, grows, ⟨more, restWires⟩, comp⟩ := ih r restWidth hL hR
      let rest := c.emitLess (l.zip r)
      let n := rest.gates.length
      change rest.wires v = _ at restWires
      change readWire (rest.wires v) (n - 1) = _ at comp
      have aBound := (hLeft a (.head _)).trans grows
      have bBound : b < n := (hRight b (.head _)).trans grows
      have beforeEnd : n - 1 < n := by change c.gates.length < n at grows; omega
      let less := rest.emit (.and b (n - 1))
      let orStage := less.emit (.or b (n - 1))
      have lessLen : less.gates.length = n + 1 := by simp [less, emit, n]
      have moreLen : orStage.gates.length = n + 2 := by
        change (less.gates ++ [_]).length = _
        simp [lessLen, Nat.add_assoc]
      have lessValid : less.valid = true := by
        apply emit_valid _ _ restValid
        change (decide (b < n) && decide (n - 1 < n)) = true
        simp [bBound, beforeEnd]
      have moreValid : orStage.valid = true := by
        apply emit_valid _ _ lessValid
        simp [BooleanGate.ready, lessLen, show b < n + 1 by omega,
          show n - 1 < n + 1 by omega]
      have both := finish_wires rest a b v aBound bBound
      change c.gates.length < n at grows
      change a < n at aBound
      rw [List.zip_cons_cons, emitLess_cons]
      let out := finishComparison rest a b
      change out.valid = true ∧ c.gates.length < out.gates.length ∧
        (∃ tail, out.wires v = c.wires v ++ tail) ∧
        readWire (out.wires v) (out.gates.length - 1) = _
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply emit_valid _ _ moreValid
        change (decide (a < orStage.gates.length) && decide (n < orStage.gates.length) &&
          decide (n + 1 < orStage.gates.length)) = true
        simp [moreLen, show a < n + 2 by omega]
      · rw [show out.gates.length = n + 3 from finish_size ..]
        omega
      · change ∃ tail, (finishComparison rest a b).wires v = c.wires v ++ tail
        rw [both, restWires, List.append_assoc]
        exact ⟨_, rfl⟩
      · change readWire ((finishComparison rest a b).wires v)
          ((finishComparison rest a b).gates.length - 1) = _
        rw [finish_size, both]
        have endIndex : rest.gates.length + 3 - 1 = (rest.wires v).length + 2 := by
          rw [wires_length]
          omega
        rw [endIndex, readWire_append_add]
        change cmp (readWire (rest.wires v) a) (readWire (rest.wires v) b)
          (readWire (rest.wires v) (n - 1)) = _
        rw [comp, restWires]
        rw [readWire_append_lt _ _ _ (by simpa only [wires_length] using hLeft a (.head _)),
          readWire_append_lt _ _ _ (by simpa only [wires_length] using hRight b (.head _))]
        simpa only [List.map_cons] using
          cmp_unsigned (readWire (c.wires v) a) (readWire (c.wires v) b)
            (by simpa only [List.length_map] using restWidth :
              (l.map (readWire (c.wires v))).length = (r.map (readWire (c.wires v))).length)

/-- Compare the unsigned outputs of two equal-width circuits on the
same external input. -/
def compareOutputs (left right : BooleanCircuit) : BooleanCircuit :=
  let base := left.parallel right
  let output := base.emitLess
    ((base.outputs.take left.outputWidth).zip (base.outputs.drop left.outputWidth))
  output.withOutputs [output.gates.length - 1]

theorem compareOutputs_input (left right : BooleanCircuit) :
    (left.compareOutputs right).inputWidth = left.inputWidth := rfl

theorem compareOutputs_correct (left right : BooleanCircuit) (v : Bits)
    (lv : left.valid = true) (rv : right.valid = true)
    (input : left.inputWidth = right.inputWidth) (width : v.length = left.inputWidth)
    (output : left.outputWidth = right.outputWidth) :
    (left.compareOutputs right).valid = true ∧
      (left.compareOutputs right).eval v = [decide (unsigned (left.eval v) < unsigned (right.eval v))] := by
  obtain ⟨valid, merged⟩ := parallel_correct left right v lv rv input width
  let base := left.parallel right
  let a := base.outputs.take left.outputWidth
  let b := base.outputs.drop left.outputWidth
  let c := base.emitLess (a.zip b)
  have aBound (i : Nat) (h : i ∈ a) : i < base.gates.length :=
    pins_bounded _ valid i (List.mem_of_mem_take h)
  have bBound (i : Nat) (h : i ∈ b) : i < base.gates.length :=
    pins_bounded _ valid i (List.mem_of_mem_drop h)
  have baseReads : base.outputs.map (readWire (base.wires v)) = left.eval v ++ right.eval v :=
    merged
  have aReads : a.map (readWire (base.wires v)) = left.eval v := by
    unfold a
    rw [List.map_take, baseReads, ← left.eval_length v, List.take_left]
  have bReads : b.map (readWire (base.wires v)) = right.eval v := by
    unfold b
    rw [List.map_drop, baseReads, ← left.eval_length v, List.drop_left]
  have widths : a.length = b.length := by
    have first := congrArg List.length aReads
    have second := congrArg List.length bReads
    simp only [List.length_map, eval_length] at first second
    exact first.trans (output.trans second.symm)
  obtain ⟨validOut, grows, _, bit⟩ := emitLess_correct base a b v valid widths aBound bBound
  have enough : c.gates.length - 1 < c.gates.length := by
    change base.gates.length < c.gates.length at grows
    omega
  constructor
  · apply withOutputs_valid _ _ validOut
    intro i h
    have eq : i = c.gates.length - 1 := List.mem_singleton.mp h
    exact eq ▸ enough
  · change [readWire (c.wires v) (c.gates.length - 1)] = _
    rw [bit, aReads, bReads]

end TFNP.BooleanCircuit
