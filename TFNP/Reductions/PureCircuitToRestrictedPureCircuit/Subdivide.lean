import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.CloseUnusedInputs
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.Incidence
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.LocalGadgets

/-!
# Bipartite subdivision of a circuit with unique input occurrences

For each original wire, send its value through NOT, PURIFY, and NOT.
The outgoing wire is on the opposite side of the bipartition, and it
retains the original value whenever that value was pure. Each original
gate keeps its outputs and uses these outgoing wires as its inputs.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Appendix A.2, Step 2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuit

open PureCircuit

private def shiftInputs (offset : Nat) : Gate → Gate
  | .not a out => .not (offset + a) out
  | .nor a b out => .nor (offset + a) (offset + b) out
  | .and a b out => .and (offset + a) (offset + b) out
  | .purify a l r => .purify (offset + a) l r

private theorem shift_inputs (offset : Nat) (g : Gate) :
    (shiftInputs offset g).inputs = g.inputs.map (offset + ·) := by cases g <;> rfl

private theorem shift_outputs (offset : Nat) (g : Gate) :
    (shiftInputs offset g).outputs = g.outputs := by cases g <;> rfl

private def firstGate (n i : Nat) : Gate := .not i (n + i)
private def splitGate (n i : Nat) : Gate := .purify (n + i) (2 * n + i) (3 * n + i)
private def lastGate (n i : Nat) : Gate := .not (2 * n + i) (4 * n + i)

private def chainGates (n : Nat) : List Gate :=
  let ports := List.range n
  ports.map (firstGate n) ++ ports.map (splitGate n) ++ ports.map (lastGate n)

private def colorBlocks (n : Nat) (blocks : List Bool) : Bits :=
  blocks.flatMap (fun side => List.replicate n side)

/-- Use five consecutive banks of wires, keeping all original wire indices. -/
def subdivide (x : PureCircuit.Instance) : Instance :=
  let n := x.nodes.length
  ⟨⟨List.replicate (5 * n) (), x.gates.map (shiftInputs (4 * n)) ++ chainGates n⟩,
    colorBlocks n [false, true, false, false, true]⟩

private theorem color_at (n : Nat) (blocks : List Bool) (k i : Nat) (hi : i < n) :
    color (colorBlocks n blocks) (k * n + i) = color blocks k := by
  induction blocks generalizing k with
  | nil => simp [color, colorBlocks]
  | cons side rest ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, color, colorBlocks, List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    | succ k =>
      have b : (List.replicate n side).length ≤ (k + 1) * n + i := by
        simp only [List.length_replicate, Nat.succ_mul]
        omega
      simp only [colorBlocks, List.flatMap_cons, color]
      rw [List.getElem?_append_right b]
      simp only [List.length_replicate, List.getElem?_cons_succ]
      have index : (k + 1) * n + i - n = k * n + i := by rw [Nat.succ_mul]; omega
      rw [index]
      exact ih k

private theorem facts_of_valid (x : PureCircuit.Instance) (valid : x.valid = true) :
    (∀ g ∈ x.gates, g.wellFormed x.nodes.length = true) ∧
      x.outputWires.length = x.nodes.length ∧ x.outputWires.Nodup := by
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at valid
  exact ⟨valid.1.1, valid.1.2, List.nodup_iff_length_dedup_eq.mpr (valid.2.trans valid.1.2.symm)⟩

private theorem wire_bound {g : Gate} {n i : Nat} (good : g.wellFormed n = true)
    (hi : i ∈ g.inputs ++ g.outputs) : i < n := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
  exact good.1 _ hi

private theorem map_wires (g : Gate) {n : Nat} (good : g.wellFormed n = true) :
    (shiftInputs (4 * n) g).wellFormed (5 * n) = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, shift_inputs, shift_outputs] at good ⊢
  have old := List.nodup_append'.mp (List.nodup_iff_length_dedup_eq.mpr good.2)
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with input | output
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp input
      have bound := good.1 i (List.mem_append_left _ hi)
      omega
    · have bound := good.1 v (List.mem_append_right _ output)
      omega
  · apply List.nodup_iff_length_dedup_eq.mp
    refine List.nodup_append'.mpr ⟨old.1.map (fun _ _ h => by omega), old.2.1, ?_⟩
    apply List.disjoint_left.mpr
    intro v hv ho
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have bound := good.1 (4 * n + i) (List.mem_append_right _ ho)
    omega

private theorem chain_mem {n : Nat} {g : Gate} (h : g ∈ chainGates n) :
    ∃ i < n, g = firstGate n i ∨ g = splitGate n i ∨ g = lastGate n i := by
  rcases List.mem_append.mp h with left | right
  · rcases List.mem_append.mp left with first | second
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp first
      exact ⟨i, List.mem_range.mp hi, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp second
      exact ⟨i, List.mem_range.mp hi, Or.inr (Or.inl rfl)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp right
    exact ⟨i, List.mem_range.mp hi, Or.inr (Or.inr rfl)⟩

private theorem chain_wires {n : Nat} {g : Gate} (gmem : g ∈ chainGates n) :
    g.wellFormed (5 * n) = true := by
  obtain ⟨i, hi, rfl | rfl | rfl⟩ := chain_mem gmem
  · simp [firstGate, Gate.wellFormed, Gate.inputs, Gate.outputs,
      (show i < 5 * n by omega), (show n + i < 5 * n by omega), (show n ≠ 0 by omega)]
  · simp [splitGate, Gate.wellFormed, Gate.inputs, Gate.outputs,
      (show n + i < 5 * n by omega), (show 2 * n + i < 5 * n by omega),
      (show 3 * n + i < 5 * n by omega), (show n ≠ 2 * n by omega),
      (show n ≠ 3 * n by omega), (show 2 * n ≠ 3 * n by omega)]
  · simp [lastGate, Gate.wellFormed, Gate.inputs, Gate.outputs,
      (show 2 * n + i < 5 * n by omega), (show 4 * n + i < 5 * n by omega),
      (show 2 * n ≠ 4 * n by omega)]

private theorem flatMap_singletons {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem pairs_perm {α β : Type} (ports : List α) (f g : α → β) :
    (ports.flatMap (fun x => [f x, g x])).Perm (ports.map f ++ ports.map g) := by
  induction ports with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

private theorem subdivision_outputs (x : PureCircuit.Instance) :
    let n := x.nodes.length
    (subdivide x).circuit.outputWires.Perm
      ((((x.outputWires ++ List.range' n n) ++ List.range' (2 * n) n) ++
        List.range' (3 * n) n) ++ List.range' (4 * n) n) := by
  let n := x.nodes.length
  have chainOutputs : (chainGates n).flatMap Gate.outputs =
      (List.range n).map (n + ·) ++ (List.range n).flatMap (fun i => [2 * n + i, 3 * n + i]) ++
        (List.range n).map (4 * n + ·) := by
    simp only [chainGates, List.flatMap_append, List.flatMap_map, firstGate, splitGate, lastGate,
      Gate.outputs, flatMap_singletons]
  change ((x.gates.map (shiftInputs (4 * n)) ++ chainGates n).flatMap Gate.outputs).Perm _
  rw [List.flatMap_append, chainOutputs, List.flatMap_map]
  simp only [shift_outputs, List.range'_eq_map_range, PureCircuit.Instance.outputWires]
  have paired := pairs_perm (List.range n) (2 * n + ·) (3 * n + ·)
  simpa only [List.append_assoc, n] using
    ((paired.append_right ((List.range n).map (4 * n + ·))).append_left
    (x.gates.flatMap Gate.outputs ++ (List.range n).map (n + ·)))

private theorem subdivision_inputs (x : PureCircuit.Instance) :
    let n := x.nodes.length
    (subdivide x).circuit.gates.flatMap Gate.inputs =
      ((x.gates.flatMap Gate.inputs).map (4 * n + ·) ++ List.range n) ++
        List.range' n n ++ List.range' (2 * n) n := by
  let n := x.nodes.length
  change (x.gates.map (shiftInputs (4 * n)) ++ chainGates n).flatMap Gate.inputs = _
  simp only [chainGates, List.flatMap_append, List.flatMap_map, shift_inputs]
  rw [← List.map_flatMap]
  simp only [firstGate, splitGate, lastGate, Gate.inputs, flatMap_singletons,
    List.range'_eq_map_range, List.append_assoc]
  simp [n]

private theorem append_bank {xs : List Nat} {n start : Nat} (unique : xs.Nodup)
    (bounds : ∀ i ∈ xs, i < start) : (xs ++ List.range' start n).Nodup := by
  refine List.nodup_append'.mpr ⟨unique, List.nodup_range', List.disjoint_left.mpr ?_⟩
  intro i old new
  exact ((List.mem_range'_1.mp new).1.not_gt) (bounds i old)

private theorem bank_end {xs : List Nat} {n start : Nat} (bounds : ∀ i ∈ xs, i < start) :
    ∀ i ∈ xs ++ List.range' start n, i < start + n := by
  intro i h
  exact (List.mem_append.mp h).elim (fun old => (bounds i old).trans_le (Nat.le_add_right _ _))
    (fun new => (List.mem_range'_1.mp new).2)

private theorem subdivision_output_facts (x : PureCircuit.Instance) (valid : x.valid = true) :
    (subdivide x).circuit.outputWires.length = 5 * x.nodes.length ∧
      (subdivide x).circuit.outputWires.Nodup := by
  obtain ⟨good, oldLength, oldUnique⟩ := facts_of_valid x valid
  let n := x.nodes.length
  have oldBound (i : Nat) (hi : i ∈ x.outputWires) : i < n := by
    obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hi
    exact wire_bound (good g hg) (List.mem_append_right _ hp)
  have p := subdivision_outputs x
  refine ⟨?_, p.nodup_iff.mpr ?_⟩
  · have width := p.length_eq
    simp only [List.length_append, List.length_range', oldLength] at width
    omega
  · have b2 := bank_end (n := n) oldBound
    have b3 := bank_end (n := n) (start := 2 * n) (by simpa only [two_mul] using b2)
    have b4 := bank_end (n := n) (start := 3 * n) (by simpa only [Nat.succ_mul] using b3)
    apply append_bank _ (by simpa only [Nat.succ_mul] using b4)
    apply append_bank _ (by simpa only [Nat.succ_mul] using b3)
    apply append_bank _ (by simpa only [two_mul] using b2)
    exact append_bank oldUnique oldBound

theorem subdivide_circuit_valid (x : PureCircuit.Instance) (valid : x.valid = true) :
    (subdivide x).circuit.valid = true := by
  obtain ⟨length, unique⟩ := subdivision_output_facts x valid
  have width : (subdivide x).circuit.nodes.length = 5 * x.nodes.length := by simp [subdivide]
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, width]
  refine ⟨⟨?_, length⟩, (List.nodup_iff_length_dedup_eq.mp unique).trans length⟩
  intro g hg
  rcases List.mem_append.mp hg with old | chain
  · obtain ⟨g, original, rfl⟩ := List.mem_map.mp old
    exact map_wires g ((facts_of_valid x valid).1 g original)
  · exact chain_wires chain

private theorem subdivide_input_unique (x : PureCircuit.Instance)
    (inputUnique : (x.gates.flatMap Gate.inputs).Nodup) :
    ((subdivide x).circuit.gates.flatMap Gate.inputs).Nodup := by
  rw [subdivision_inputs]
  let n := x.nodes.length
  let shifted := (x.gates.flatMap Gate.inputs).map (4 * n + ·)
  have shiftedUnique : shifted.Nodup := inputUnique.map (fun _ _ h => by omega)
  have shiftedBound (i : Nat) (hi : i ∈ shifted) : 4 * n ≤ i := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    omega
  change (shifted ++ List.range n ++ List.range' n n ++ List.range' (2 * n) n).Nodup
  rw [List.append_assoc, List.append_assoc, List.nodup_append']
  refine ⟨shiftedUnique, ?_, List.disjoint_left.mpr ?_⟩
  · rw [← List.append_assoc]
    apply append_bank
    · exact append_bank List.nodup_range (fun i hi => List.mem_range.mp hi)
    · simpa only [two_mul] using
        (bank_end (n := n) (xs := List.range n) (fun _ hi => List.mem_range.mp hi))
  · intro i hs hr
    have bound := shiftedBound i hs
    rcases List.mem_append.mp hr with first | others
    · have h := List.mem_range.mp first
      omega
    · rcases List.mem_append.mp others with second | third
      · have h := (List.mem_range'_1.mp second).2
        omega
      · have h := (List.mem_range'_1.mp third).2
        omega

private theorem subdivide_permitted (x : PureCircuit.Instance)
    (allowed : ∀ g ∈ x.gates, permitted g = true) :
    ∀ g ∈ (subdivide x).circuit.gates, permitted g = true := by
  intro g hg
  rcases List.mem_append.mp hg with old | chain
  · obtain ⟨g, hin, rfl⟩ := List.mem_map.mp old
    have source := allowed g hin
    cases g <;> exact source
  · obtain ⟨i, _, rfl | rfl | rfl⟩ := chain_mem chain <;> rfl

private theorem subdivide_crosses (x : PureCircuit.Instance) (valid : x.valid = true) :
    ∀ g ∈ (subdivide x).circuit.gates, crosses (subdivide x).colors g = true := by
  let n := x.nodes.length
  let sides := (subdivide x).colors
  have side (k i : Nat) (hi : i < x.nodes.length) :
      color sides (k * x.nodes.length + i) = color [false, true, false, false, true] k :=
    color_at n _ k i hi
  have zero (i : Nat) (hi : i < x.nodes.length) : color sides i = false := by
    have h := side 0 i hi
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h
  have one (i : Nat) (hi : i < x.nodes.length) :
      color sides (x.nodes.length + i) = true := by
    have h := side 1 i hi
    rw [Nat.one_mul] at h
    exact h
  intro g hg
  rcases List.mem_append.mp hg with old | chain
  · obtain ⟨g, hin, rfl⟩ := List.mem_map.mp old
    have good := (facts_of_valid x valid).1 g hin
    simp only [crosses, List.all_eq_true, shift_inputs, shift_outputs]
    intro v hv u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have low := wire_bound good (List.mem_append_left _ hi)
    have high := wire_bound good (List.mem_append_right _ hu)
    change (!(color sides (4 * x.nodes.length + i) == color sides u)) = true
    rw [side 4 i low, zero u high]
    rfl
  · change crosses sides g = true
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := chain_mem chain
    · simp only [crosses, firstGate, Gate.inputs, Gate.outputs, List.all_cons, List.all_nil,
        Bool.and_true, zero i hi, one i hi]
      rfl
    · simp only [crosses, splitGate, Gate.inputs, Gate.outputs, List.all_cons, List.all_nil,
        Bool.and_true, one i hi, side 2 i hi, side 3 i hi]
      rfl
    · simp only [crosses, lastGate, Gate.inputs, Gate.outputs, List.all_cons, List.all_nil,
        Bool.and_true, side 2 i hi, side 4 i hi]
      rfl

private theorem subdivide_degree (x : PureCircuit.Instance) (valid : x.valid = true)
    (inputUnique : (x.gates.flatMap Gate.inputs).Nodup) (v : Nat) :
    vertexDegree (subdivide x).circuit.gates v ≤ 3 := by
  let n := x.nodes.length
  have ins := subdivide_input_unique x inputUnique
  have outs := (subdivision_output_facts x valid).2
  by_cases low : v < n
  · apply degree_le_of_unique_ports (outgoing := 1) (incoming := 2) ins outs
    · intro g hg hv
      rcases List.mem_append.mp hg with old | chain
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp old
        rw [shift_inputs] at hv
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        omega
      · obtain ⟨i, _, rfl | rfl | rfl⟩ := chain_mem chain
        · simp [firstGate, Gate.outputs]
        · simp only [splitGate, Gate.inputs, List.mem_singleton] at hv
          omega
        · simp [lastGate, Gate.outputs]
    · intro g _ _
      cases g <;> simp [Gate.inputs]
  · apply degree_le_of_unique_ports (outgoing := 2) (incoming := 1) ins outs
    · intro g _ _
      cases g <;> simp [Gate.outputs]
    · intro g hg hv
      rcases List.mem_append.mp hg with old | chain
      · obtain ⟨g, member, rfl⟩ := List.mem_map.mp old
        rw [shift_outputs] at hv
        exact (low (wire_bound ((facts_of_valid x valid).1 g member) (List.mem_append_right _ hv))).elim
      · obtain ⟨i, _, rfl | rfl | rfl⟩ := chain_mem chain <;>
          simp [firstGate, splitGate, lastGate, Gate.inputs]

theorem subdivide_close_valid (x : PureCircuit.Instance) (valid : x.valid = true)
    (allowed : ∀ g ∈ x.gates, permitted g = true)
    (inputUnique : (x.gates.flatMap Gate.inputs).Nodup) :
    (closeUnusedInputs (subdivide x)).valid = true := by
  apply closeUnusedInputs_valid (subdivide x) (subdivide_circuit_valid x valid)
  · simp [subdivide, colorBlocks]
    omega
  · exact subdivide_permitted x allowed
  · exact subdivide_crosses x valid
  · exact subdivide_input_unique x inputUnique
  · exact fun v _ => subdivide_degree x valid inputUnique v

private theorem chain_refines (a b c d e : Value)
    (first : Gate.acceptsNot a b = true) (middle : Gate.acceptsPurify b c d = true)
    (last : Gate.acceptsNot c e = true) : Refines a e := by
  revert first middle last
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Take the values of the original wires after subdivision. -/
def subdivideAssignment (p : PureCircuit.Instance × List Value) : List Value := p.2.take p.1.nodes.length

theorem subdivide_recovers (x : PureCircuit.Instance) (valid : x.valid = true)
    (values : List Value) (width : values.length = (subdivide x).circuit.nodes.length)
    (solves : ∀ g ∈ (subdivide x).circuit.gates, g.accepts values = true) :
    (subdivideAssignment (x, values)).length = x.nodes.length ∧
      ∀ g ∈ x.gates, g.accepts (subdivideAssignment (x, values)) = true := by
  let n := x.nodes.length
  have enough : x.nodes.length ≤ values.length := by
    rw [width]
    simp only [subdivide, List.length_replicate]
    omega
  refine ⟨by simp [subdivideAssignment, min_eq_left enough], ?_⟩
  have read (i : Nat) (hi : i < x.nodes.length) :
      Gate.read (subdivideAssignment (x, values)) i = Gate.read values i := by
    simp only [Gate.read, subdivideAssignment, List.getElem?_take_of_lt hi]
  have refines (i : Nat) (hi : i < n) :
      Refines (Gate.read values i) (Gate.read values (4 * n + i)) := by
    have pp := List.mem_range.mpr hi
    have first := solves (firstGate n i) (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, pp, rfl⟩))))
    have middle := solves (splitGate n i) (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, pp, rfl⟩))))
    have last := solves (lastGate n i) (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, pp, rfl⟩)))
    exact chain_refines _ _ _ _ _ first middle last
  intro g hg
  have good := (facts_of_valid x valid).1 g hg
  have transformed := solves (shiftInputs (4 * n) g)
    (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  have input (v : Nat) (hv : v ∈ g.inputs) :
      Refines (Gate.read (subdivideAssignment (x, values)) v) (Gate.read values (4 * n + v)) := by
    have low := wire_bound good (List.mem_append_left _ hv)
    rw [read v low]
    exact refines v low
  have output (v : Nat) (hv : v ∈ g.outputs) :
      Gate.read (subdivideAssignment (x, values)) v = Gate.read values v :=
    read v (wire_bound good (List.mem_append_right _ hv))
  cases g with
  | not a out =>
    simp only [Gate.accepts, output out (by simp [Gate.outputs])]
    exact acceptsNot_of_refines _ _ _ (input a (by simp [Gate.inputs])) transformed
  | nor a b out =>
    simp only [Gate.accepts, output out (by simp [Gate.outputs])]
    exact acceptsNor_of_refines _ _ _ _ _ (input a (by simp [Gate.inputs]))
      (input b (by simp [Gate.inputs])) transformed
  | and a b out =>
    simp only [Gate.accepts, output out (by simp [Gate.outputs])]
    exact acceptsAnd_of_refines _ _ _ _ _ (input a (by simp [Gate.inputs]))
      (input b (by simp [Gate.inputs])) transformed
  | purify a l r =>
    simp only [Gate.accepts, output l (by simp [Gate.outputs]), output r (by simp [Gate.outputs])]
    exact acceptsPurify_of_refines _ _ _ _ (input a (by simp [Gate.inputs])) transformed

theorem subdivide_close_recovers (x : PureCircuit.Instance) (valid : x.valid = true)
    (values : List Value) (checked : IsSolution (closeUnusedInputs (subdivide x)) (.assignment values)) :
    let original := restrictClosedAssignment (subdivide x, values)
    (subdivideAssignment (x, original)).length = x.nodes.length ∧
      ∀ g ∈ x.gates, g.accepts (subdivideAssignment (x, original)) = true := by
  have fit := closeUnusedInputs_recovers _ (subdivide_circuit_valid x valid) values checked
  exact subdivide_recovers x valid _ fit.1 fit.2

ptime_compile subdivide
ptime_compile subdivideAssignment

end TFNP.RestrictedPureCircuit
