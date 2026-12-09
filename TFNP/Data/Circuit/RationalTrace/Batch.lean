import TFNP.Data.Circuit.RationalTrace.Blocks

/-!
# Independent evaluations in one rational trace

Replicate a circuit for a list of input samples. Each copy writes its
own contiguous set of temporary wires. The shared trace is exactly the
concatenation of the traces that the copies produce separately.
-/

namespace TFNP.RationalCircuit

def Gate.shift (ports wires : Nat) : Gate → Gate
  | .input i => .input (ports+i)
  | .constant q => .constant q
  | .add a b => .add (wires+a) (wires+b)
  | .sub a b => .sub (wires+a) (wires+b)
  | .mul a b => .mul (wires+a) (wires+b)
  | .min a b => .min (wires+a) (wires+b)
  | .max a b => .max (wires+a) (wires+b)

private theorem read_shift_left (before xs suffix : List Rational) (i : Nat) (inside : i < xs.length) :
    read (before ++ (xs ++ suffix)) (before.length+i) = read xs i := by
  unfold read
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_append_left inside]

private theorem shift_step (beforePorts ports afterPorts beforeWires wires : List Rational)
    (g : Gate) (ready : g.ready ports.length wires.length = true) :
    (g.shift beforePorts.length beforeWires.length).step
      (beforePorts ++ (ports ++ afterPorts)) (beforeWires ++ wires) = g.step ports wires := by
  have readWires (i : Nat) : read (beforeWires ++ wires) (beforeWires.length+i) = read wires i := by
    unfold read
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  cases g with
  | input i =>
    exact read_shift_left beforePorts ports afterPorts i (by simpa only [Gate.ready, decide_eq_true_eq] using ready)
  | constant _ => rfl
  | add _ _ | sub _ _ | mul _ _ | min _ _ | max _ _ =>
    simp only [Gate.shift, Gate.step, readWires]

theorem evaluateGates_shift (beforePorts ports afterPorts beforeWires wires : List Rational)
    (gates : List Gate) (ready : validGates ports.length wires.length gates = true) :
    evaluateGates (beforePorts ++ (ports ++ afterPorts)) (beforeWires ++ wires)
      (gates.map (Gate.shift beforePorts.length beforeWires.length)) = evaluateGates ports wires gates := by
  induction gates generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp only [validGates, Bool.and_eq_true] at ready
    simp only [List.map_cons, evaluateGates, shift_step _ _ _ _ _ _ ready.1, List.append_assoc]
    let emitted := (g.step ports wires).normalize
    have tailReady : validGates ports.length (wires ++ [emitted]).length gs = true := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using ready.2
    rw [ih _ tailReady]

private theorem gate_shift_ready (g : Gate) (ports wires p w : Nat) (h : g.ready ports wires = true) :
    (g.shift p w).ready (p+ports) (w+wires) = true := by
  cases g <;> simpa only [Gate.shift, Gate.ready, Bool.and_eq_true, decide_eq_true_eq, Nat.add_lt_add_iff_left] using h

theorem validGates_shift {gates : List Gate} {ports wires : Nat}
    (h : validGates ports wires gates = true) (p w morePorts : Nat) :
    validGates (p+ports+morePorts) (w+wires) (gates.map (Gate.shift p w)) = true := by
  induction gates generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp only [validGates, List.map_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · have head := gate_shift_ready g ports wires p w h.1
      cases g <;> simp only [Gate.shift, Gate.ready] at head ⊢
      all_goals first | exact head | exact decide_eq_true ((decide_eq_true_eq.mp head).trans_le (Nat.le_add_right ..))
    · simpa only [Nat.add_assoc] using ih h.2

def batchGates (c : Circuit) (first count : Nat) : List Gate :=
  (List.range' first count).flatMap fun i =>
    c.gates.map (Gate.shift (c.inputs.length*i) (c.gates.length*i))

def batchCircuit (c : Circuit) (samples : List (List Rational)) : Circuit :=
  ⟨samples.flatMap (fun _ => c.inputs), batchGates c 0 samples.length, []⟩

private theorem flat_ports_length (c : Circuit) (samples : List (List Rational))
    (width : ∀ sample ∈ samples, sample.length = c.inputs.length) :
    samples.flatten.length = c.inputs.length * samples.length := by
  induction samples with
  | nil => simp
  | cons head tail ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ,
      width _ (List.mem_cons_self ..), ih (fun a h => width a (List.mem_cons_of_mem _ h)),
      Nat.add_comm]

theorem batchCircuit_gates_ready (c : Circuit) (samples : List (List Rational))
    (width : ∀ sample ∈ samples, sample.length = c.inputs.length)
    (ready : validGates c.inputs.length 0 c.gates = true) :
    validGates samples.flatten.length 0 (batchCircuit c samples).gates = true := by
  unfold batchCircuit batchGates
  apply validGates_rangeBlocks (base := 0) (stride := c.gates.length) (first := 0)
  · intro i
    exact List.length_map _
  · intro i present
    have inside := (List.mem_range'_1.mp present).2
    rw [flat_ports_length c samples width, Nat.zero_add]
    let more := c.inputs.length * (samples.length-(i+1))
    have split := Nat.mul_add c.inputs.length (i+1) (samples.length-(i+1))
    rw [Nat.add_sub_of_le (by omega : i+1 ≤ samples.length), Nat.mul_succ] at split
    rw [split]
    simpa only [Nat.add_zero] using
      validGates_shift ready (c.inputs.length*i) (c.gates.length*i) more

theorem evaluateGates_append (ports before : List Rational) (first second : List Gate) :
    evaluateGates ports before (first ++ second) =
      evaluateGates ports before first ++
      evaluateGates ports (before ++ evaluateGates ports before first) second := by
  induction first generalizing before with
  | nil => simp [evaluateGates]
  | cons g gs ih =>
    simp only [List.cons_append, evaluateGates, ih, List.append_assoc]
    rfl

private theorem evaluate_batchGates (c : Circuit) (samples : List (List Rational))
    (width : ∀ sample ∈ samples, sample.length = c.inputs.length)
    (ready : validGates c.inputs.length 0 c.gates = true)
    (first : Nat) (portPrefix wirePrefix : List Rational)
    (portCount : portPrefix.length = c.inputs.length*first)
    (wireCount : wirePrefix.length = c.gates.length*first) :
    evaluateGates (portPrefix ++ samples.flatten) wirePrefix (batchGates c first samples.length) =
      samples.flatMap c.evaluate := by
  induction samples generalizing first portPrefix wirePrefix with
  | nil => rfl
  | cons head tail ih =>
    have headCount := width _ (List.mem_cons_self ..)
    have restCount (xs : List Rational) (member : xs ∈ tail) := width xs (List.mem_cons_of_mem _ member)
    have headReady : validGates head.length 0 c.gates = true := by rw [headCount]; exact ready
    have evaluated := evaluateGates_shift portPrefix head tail.flatten wirePrefix [] c.gates headReady
    simp only [List.append_nil] at evaluated
    rw [portCount, wireCount] at evaluated
    simp only [batchGates, List.length_cons, List.range'_succ, List.flatMap_cons, List.flatten_cons]
    rw [evaluateGates_append, evaluated]
    have nextPorts : (portPrefix ++ head).length = c.inputs.length*(first+1) := by
      rw [List.length_append, portCount, headCount, Nat.mul_succ]
    have nextWires : (wirePrefix ++ c.evaluate head).length = c.gates.length*(first+1) := by
      rw [List.length_append, Circuit.evaluate, evaluateGates_length, wireCount, Nat.mul_succ]
    rw [← List.append_assoc]
    exact congrArg (c.evaluate head ++ ·) (ih restCount (first+1) _ _ nextPorts nextWires)

theorem batchCircuit_evaluate (c : Circuit) (samples : List (List Rational))
    (width : ∀ sample ∈ samples, sample.length = c.inputs.length)
    (ready : validGates c.inputs.length 0 c.gates = true) :
    (batchCircuit c samples).evaluate samples.flatten = samples.flatMap c.evaluate := by
  simpa only [Circuit.evaluate, batchCircuit, List.nil_append] using
    evaluate_batchGates c samples width ready 0 [] [] (by simp) (by simp)

end TFNP.RationalCircuit
