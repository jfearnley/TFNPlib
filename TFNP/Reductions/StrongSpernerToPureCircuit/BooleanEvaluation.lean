import TFNP.Reductions.StrongSpernerToPureCircuit.LowerGate

/-!
# Evaluating a Boolean labeling circuit on a pure column

Allocate one output wire for each Boolean gate at the end of its block.
The allocation depends only on the gate widths. Emission uses the same
plan throughout, so references to prior Boolean gates are direct lookups.
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit PTime.Encoding LabelBlock

structure BooleanBlock where
  gates : List Gate
  next : Nat
  pins : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

private def gatePins (fresh : Nat) : List BooleanGate → List Nat
  | [] => []
  | g :: rest => (fresh + gateWidth g - 1) :: gatePins (fresh + gateWidth g) rest

private def gateEnd (fresh : Nat) (gs : List BooleanGate) : Nat :=
  gs.foldl (fun n g => n + gateWidth g) fresh

def booleanWidth (c : BooleanCircuit) : Nat := constantWidth + (c.gates.map gateWidth).sum

private def emitGates (ports wires : List Nat) (constantStart fresh : Nat) : List BooleanGate → List Gate
  | [] => []
  | g :: rest => (lowerGate ports wires constantStart fresh g).gates ++
      emitGates ports wires constantStart (fresh + gateWidth g) rest

/-- Inline a Boolean circuit with inputs already allocated in the target. -/
def compileBoolean (input : BooleanCircuit × List Nat × Nat) : BooleanBlock :=
  let (c, ports, fresh) := input
  let seeded := constants (pinAt ports 0) fresh
  let start := fresh + constantWidth
  let plan := gatePins start c.gates
  ⟨seeded.gates ++ emitGates ports plan fresh start c.gates,
    gateEnd start c.gates, c.outputs.map (pinAt plan)⟩

private theorem gateEnd_size (fresh : Nat) (gs : List BooleanGate) :
    gateEnd fresh gs = fresh + (gs.map gateWidth).sum := by
  induction gs generalizing fresh with
  | nil => simp [gateEnd]
  | cons g rest ih =>
    change gateEnd (fresh + gateWidth g) rest = _
    rw [ih]
    simp [Nat.add_assoc]

theorem compileBoolean_next (c : BooleanCircuit) (ports : List Nat) (fresh : Nat) :
    (compileBoolean (c, ports, fresh)).next = fresh + booleanWidth c := by
  simp only [compileBoolean, gateEnd_size, booleanWidth, Nat.add_assoc]

private theorem width_pos (g : BooleanGate) : 0 < gateWidth g := by
  cases g with
  | equal left right => simp only [gateWidth]; split <;> omega
  | input | const | not | and | or | select => simp [gateWidth]

private theorem gateEnd_advances (fresh : Nat) (gs : List BooleanGate) : fresh ≤ gateEnd fresh gs := by
  induction gs generalizing fresh with
  | nil => exact Nat.le_refl _
  | cons g rest ih => exact (Nat.le_add_right _ _).trans (ih (fresh + gateWidth g))

private theorem gatePins_length (fresh : Nat) (gs : List BooleanGate) : (gatePins fresh gs).length = gs.length := by
  induction gs generalizing fresh with
  | nil => rfl
  | cons g rest ih => simp only [gatePins, List.length_cons, ih]

private theorem gatePins_bound (fresh : Nat) (gs : List BooleanGate) :
    ∀ w ∈ gatePins fresh gs, w < gateEnd fresh gs := by
  induction gs generalizing fresh with
  | nil => simp [gatePins]
  | cons g rest ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact (by have := width_pos g; omega : fresh + gateWidth g - 1 < fresh + gateWidth g).trans_le
        (gateEnd_advances _ _)
    · exact ih _ w later

private theorem pinAt_append (left right : List Nat) {i : Nat} (hi : i < left.length) :
    pinAt (left ++ right) i = pinAt left i := by
  simp only [pinAt, List.getElem?_append_left hi]

private theorem pinAt_member {wires : List Nat} {i : Nat} (hi : i < wires.length) : pinAt wires i ∈ wires := by
  simp only [pinAt, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private theorem output_ranges {fresh next finish : Nat} (ordered : fresh ≤ next ∧ next ≤ finish) :
    List.range' fresh (next - fresh) ++ List.range' next (finish - next) =
      List.range' fresh (finish - fresh) := by
  have start : fresh + (next - fresh) = next := by omega
  have span : next - fresh + (finish - next) = finish - fresh := by omega
  simpa only [start, span] using
    (List.range'_append_1 (s := fresh) (m := next - fresh) (n := finish - next))

structure GateWiring (fresh finish : Nat) (gates : List Gate) : Prop where
  outputs : gates.flatMap Gate.outputs = List.range' fresh (finish - fresh)
  basis : ∀ g ∈ gates, g.baseGate = true
  valid : ∀ g ∈ gates, g.wellFormed finish = true

private theorem extend_gate {g : Gate} {old cap : Nat} (valid : g.wellFormed old = true) (le : old ≤ cap) :
    g.wellFormed cap = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  exact ⟨fun i hi => (valid.1 i hi).trans_le le, valid.2⟩

theorem GateWiring.append {fresh middle finish : Nat} {left right : List Gate}
    (first : GateWiring fresh middle left) (second : GateWiring middle finish right)
    (ordered : fresh ≤ middle ∧ middle ≤ finish) : GateWiring fresh finish (left ++ right) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_append, first.outputs, second.outputs, output_ranges ordered]
  · intro g hg
    exact (List.mem_append.mp hg).elim (first.basis g) (second.basis g)
  · intro g hg
    exact (List.mem_append.mp hg).elim (fun hl => extend_gate (first.valid g hl) ordered.2) (second.valid g)

/-- Consecutive blocks of a fixed width compose without merging their
internal gate proofs. -/
theorem GateWiring.indexed (base stride first count : Nat) (blocks : Nat → List Gate)
    (wired : ∀ i ∈ List.range' first count, GateWiring (base + stride * i) (base + stride * (i + 1)) (blocks i)) :
    GateWiring (base + stride * first) (base + stride * (first + count))
      ((List.range' first count).flatMap blocks) := by
  induction count generalizing first with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ count ih =>
    have start : first ∈ List.range' first (count + 1) := List.mem_cons_self ..
    have next := ih (first + 1) (fun i hi => wired i (List.mem_cons_of_mem _ hi))
    have middle : base + stride * first ≤ base + stride * (first + 1) := by rw [Nat.mul_succ]; omega
    have finish : base + stride * (first + 1) ≤ base + stride * (first + 1 + count) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left stride (Nat.le_add_right _ _)) base
    have joined := (wired first start).append next ⟨middle, finish⟩
    rw [show first + 1 + count = first + (count + 1) by omega] at joined
    simpa only [List.range'_succ, List.flatMap_cons] using joined

private theorem emit_wiring (ports : List Nat) (constantStart fresh : Nat) (prior : List Nat) (gs : List BooleanGate)
    (portsReady : ∀ i < ports.length, pinAt ports i < fresh)
    (prefixReady : ∀ i ∈ prior, i < fresh)
    (space : constantStart + constantWidth ≤ fresh)
    (ready : BooleanCircuit.validGates ports.length prior.length gs = true) :
    GateWiring fresh (gateEnd fresh gs) (emitGates ports (prior ++ gatePins fresh gs) constantStart fresh gs) := by
  induction gs generalizing fresh prior with
  | nil => exact ⟨by simp [emitGates, gateEnd], by simp [emitGates], by simp [emitGates]⟩
  | cons g rest ih =>
    let wires := prior ++ gatePins fresh (g :: rest)
    let head := lowerGate ports wires constantStart fresh g
    let next := fresh + gateWidth g
    let nextPrefix := prior ++ [next - 1]
    have ordered : fresh ≤ next := Nat.le_add_right ..
    have hwidth : head.next = next := lowerGate_next ..
    have split : wires = nextPrefix ++ gatePins next rest := by
      simp only [wires, gatePins, nextPrefix, next, List.append_assoc, List.cons_append, List.nil_append]
    have early (i : Nat) (hi : i < prior.length) : pinAt wires i < fresh := by
      rw [show wires = prior ++ gatePins fresh (g :: rest) from rfl, pinAt_append _ _ hi]
      exact prefixReady _ (pinAt_member hi)
    have ready' : g.ready ports.length prior.length = true ∧
        BooleanCircuit.validGates ports.length (prior.length + 1) rest = true :=
      by simpa only [BooleanCircuit.validGates, Bool.and_eq_true] using ready
    have first : Wiring fresh head := lowerGate_wiring ports wires constantStart fresh prior.length g
      portsReady early space ready'.1
    have prior' (i : Nat) (mem : i ∈ nextPrefix) : i < next := by
      rcases List.mem_append.mp mem with previous | new
      · exact (prefixReady i previous).trans_le ordered
      · have same : i = next - 1 := List.mem_singleton.mp new
        have positive := width_pos g
        rw [same]
        unfold next
        omega
    have tailReady : BooleanCircuit.validGates ports.length nextPrefix.length rest = true := by
      simpa only [nextPrefix, List.length_append, List.length_cons, List.length_nil] using ready'.2
    have later := ih next nextPrefix (fun i hi => (portsReady i hi).trans_le ordered) prior'
      (space.trans ordered) tailReady
    rw [← split] at later
    change GateWiring fresh (gateEnd next rest) (head.gates ++ emitGates ports wires constantStart next rest)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatMap_append, first.outputs, hwidth, later.outputs]
      exact output_ranges ⟨ordered, gateEnd_advances _ _⟩
    · intro k hk
      exact (List.mem_append.mp hk).elim (first.basis k) (later.basis k)
    · intro k hk
      have room : head.next ≤ gateEnd next rest := hwidth.symm ▸ gateEnd_advances _ _
      exact (List.mem_append.mp hk).elim (fun hp => extend_gate (first.valid k hp) room) (later.valid k)

theorem compileBoolean_wiring (c : BooleanCircuit) (ports : List Nat) (fresh : Nat)
    (valid : c.valid = true) (portCount : ports.length = c.inputWidth) (seed : 0 < ports.length)
    (portsReady : ∀ i < ports.length, pinAt ports i < fresh) :
    GateWiring fresh (compileBoolean (c, ports, fresh)).next (compileBoolean (c, ports, fresh)).gates := by
  let start := fresh + constantWidth
  let seeded := constants (pinAt ports 0) fresh
  have reserve : fresh ≤ start := Nat.le_add_right ..
  have first : Wiring fresh seeded := constants_wiring (portsReady 0 seed)
  have facts : BooleanCircuit.validGates c.inputWidth 0 c.gates = true ∧
      c.outputs.all (· < c.gates.length) = true := by
    simpa only [BooleanCircuit.valid, Bool.and_eq_true] using valid
  have later := emit_wiring ports fresh start [] c.gates (fun i hi => (portsReady i hi).trans_le reserve)
    (by simp) (Nat.le_refl _) (by simpa only [portCount, List.length_nil] using facts.1)
  have later' : GateWiring start (gateEnd start c.gates) (emitGates ports (gatePins start c.gates) fresh start c.gates) := later
  change GateWiring fresh (gateEnd start c.gates) (seeded.gates ++ emitGates ports (gatePins start c.gates) fresh start c.gates)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_append, first.outputs, later'.outputs, show seeded.next = start from constants_next ..]
    exact output_ranges ⟨reserve, gateEnd_advances _ _⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (first.basis g) (later'.basis g)
  · intro g hg
    exact (List.mem_append.mp hg).elim (fun firstGate => extend_gate (first.valid g firstGate) (gateEnd_advances _ _))
      (later'.valid g)

theorem compileBoolean_pinCount (c : BooleanCircuit) (ports : List Nat) (fresh : Nat) :
    (compileBoolean (c, ports, fresh)).pins.length = c.outputWidth := by
  simp [compileBoolean, BooleanCircuit.outputWidth]

theorem compileBoolean_pins_bound (c : BooleanCircuit) (ports : List Nat) (fresh : Nat) (valid : c.valid = true) :
    ∀ i ∈ (compileBoolean (c, ports, fresh)).pins, i < (compileBoolean (c, ports, fresh)).next := by
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have jwidth : j < (gatePins (fresh + constantWidth) c.gates).length := by
    rw [gatePins_length]
    exact valid.2 j hj
  exact gatePins_bound _ _ _ (pinAt_member jwidth)

private theorem emit_correct (ports : List Nat) (constantStart fresh : Nat) (prior : List Nat) (gs : List BooleanGate)
    (values : List Value) (portBits prefixBits : Bits)
    (portValues : ∀ i < ports.length, Gate.read values (pinAt ports i) = signValue (portBits[i]?.getD false))
    (prefixValues : ∀ i < prior.length, Gate.read values (pinAt prior i) = signValue (prefixBits[i]?.getD false))
    (prefixLength : prior.length = prefixBits.length)
    (zero : Gate.read values (falsePin constantStart) = .zero)
    (one : Gate.read values (truePin constantStart) = .one)
    (ready : BooleanCircuit.validGates ports.length prior.length gs = true)
    (accepted : ∀ k ∈ emitGates ports (prior ++ gatePins fresh gs) constantStart fresh gs, k.accepts values = true) :
    ∀ i < (prior ++ gatePins fresh gs).length,
      Gate.read values (pinAt (prior ++ gatePins fresh gs) i) =
        signValue ((BooleanCircuit.evalGates portBits prefixBits gs)[i]?.getD false) := by
  induction gs generalizing fresh prior prefixBits with
  | nil => simpa only [gatePins, List.append_nil, BooleanCircuit.evalGates] using prefixValues
  | cons g rest ih =>
    let wires := prior ++ gatePins fresh (g :: rest)
    let head := lowerGate ports wires constantStart fresh g
    let next := fresh + gateWidth g
    let nextPrefix := prior ++ [next - 1]
    let bit := g.eval portBits prefixBits
    have layout : wires = nextPrefix ++ gatePins next rest := by
      simp only [wires, gatePins, nextPrefix, next, List.append_assoc, List.cons_append, List.nil_append]
    have ready' : g.ready ports.length prior.length = true ∧
        BooleanCircuit.validGates ports.length (prior.length + 1) rest = true :=
      by simpa only [BooleanCircuit.validGates, Bool.and_eq_true] using ready
    have earlier (i : Nat) (hi : i < prior.length) :
        Gate.read values (pinAt wires i) = signValue (prefixBits[i]?.getD false) := by
      rw [show wires = prior ++ gatePins fresh (g :: rest) from rfl, pinAt_append _ _ hi]
      exact prefixValues i hi
    have accepted' : ∀ k ∈ head.gates ++ emitGates ports wires constantStart next rest, k.accepts values = true :=
      accepted
    have emits := lowerGate_correct ports wires constantStart fresh prior.length g values portBits prefixBits
      portValues earlier zero one ready'.1 (fun k hk => accepted' k (List.mem_append_left _ hk))
    have outputEq : head.output = next - 1 := (lowerGate_output ..).trans (congrArg (· - 1) (lowerGate_next ..))
    change Gate.read values head.output = signValue bit at emits
    rw [outputEq] at emits
    have nextValues (i : Nat) (hi : i < nextPrefix.length) :
        Gate.read values (pinAt nextPrefix i) = signValue ((prefixBits ++ [bit])[i]?.getD false) := by
      by_cases before : i < prior.length
      · have beforeBits : i < prefixBits.length := prefixLength ▸ before
        rw [show nextPrefix = prior ++ [next - 1] from rfl, pinAt_append _ _ before,
          List.getElem?_append_left beforeBits]
        exact prefixValues i before
      · have eq : i = prior.length := by
          simp only [nextPrefix, List.length_append, List.length_cons, List.length_nil] at hi
          omega
        subst i
        have bound : prefixBits.length ≤ prior.length := prefixLength.symm.le
        have samePin : pinAt nextPrefix prior.length = next - 1 := by
          simp only [nextPrefix, pinAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        have sameBit : (prefixBits ++ [bit])[prior.length]?.getD false = bit := by
          rw [List.getElem?_append_right bound, prefixLength, Nat.sub_self]
          rfl
        rw [samePin, sameBit]
        exact emits
    have nextReady : BooleanCircuit.validGates ports.length nextPrefix.length rest = true := by
      simpa only [nextPrefix, List.length_append, List.length_cons, List.length_nil] using ready'.2
    have laterAccepted : ∀ k ∈ emitGates ports (nextPrefix ++ gatePins next rest) constantStart next rest,
        k.accepts values = true := by
      intro k hk
      rw [← layout] at hk
      exact accepted' k (List.mem_append_right _ hk)
    have proof := ih next nextPrefix (prefixBits ++ [bit]) nextValues
      (by simp [nextPrefix, prefixLength]) nextReady laterAccepted
    rw [← layout] at proof
    exact proof

theorem compileBoolean_correct (c : BooleanCircuit) (ports : List Nat) (fresh : Nat)
    (values : List Value) (bits : Bits) (valid : c.valid = true) (portCount : ports.length = c.inputWidth)
    (nonempty : 0 < ports.length)
    (input : ∀ i < ports.length, Gate.read values (pinAt ports i) = signValue (bits[i]?.getD false))
    (accepted : ∀ g ∈ (compileBoolean (c, ports, fresh)).gates, g.accepts values = true) :
    (compileBoolean (c, ports, fresh)).pins.map (Gate.read values) = (c.eval bits).map signValue := by
  let start := fresh + constantWidth
  let plan := gatePins start c.gates
  let seeded := constants (pinAt ports 0) fresh
  have accepts' : ∀ g ∈ seeded.gates ++ emitGates ports plan fresh start c.gates, g.accepts values = true := accepted
  have ⟨zero, one⟩ := constants_correct values (pinAt ports 0) fresh _ (input 0 nonempty)
    (fun g hg => accepts' g (List.mem_append_left _ hg))
  simp only [BooleanCircuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  have source := emit_correct ports fresh start [] c.gates values bits [] input (by simp) rfl zero one
    (by simpa only [portCount, List.length_nil] using valid.1)
    (fun g hg => accepts' g (List.mem_append_right _ hg))
  simp only [List.nil_append] at source
  simp only [compileBoolean, BooleanCircuit.eval, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  exact source i (by rw [gatePins_length]; exact valid.2 i hi)

ptime_compile compileBoolean

end TFNP.StrongSpernerToPureCircuit
