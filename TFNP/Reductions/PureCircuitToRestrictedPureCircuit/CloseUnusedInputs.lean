import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.Incidence

/-!
# Closing unused PureCircuit inputs

For each old wire, add two auxiliary wires with opposite colors. An unused
wire becomes the first input of an AND gate in a two-wire feedback loop.
For a used wire, the same two new wires form a separate double-NOT loop.
Both loops preserve bipartiteness and have degree at most three. The new
wires occur exactly once as inputs and as outputs.

## References

Deligkas, Fearnley, Hollender and Melissourgos repair unused inputs in Step 3
of Appendix A.2 of [Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
The construction here uses an independent feedback loop at each such input.
-/

namespace TFNP.RestrictedPureCircuit

open PureCircuit

private def firstLoopGate (used : List Nat) (n i : Nat) : Gate :=
  if used.contains i then .not (n + i) (2 * n + i)
  else .and i (n + i) (2 * n + i)

private def secondLoopGate (n i : Nat) : Gate := .not (2 * n + i) (n + i)

private def firstLoopGates (used : List Nat) (n : Nat) : List Gate :=
  (List.range n).map (firstLoopGate used n)

private def secondLoopGates (n : Nat) : List Gate := (List.range n).map (secondLoopGate n)

/-- Fill every unused input without changing the original gates or their indices. -/
def closeUnusedInputs (x : Instance) : Instance :=
  let n := x.circuit.nodes.length
  let inputs := x.circuit.gates.flatMap Gate.inputs
  ⟨⟨x.circuit.nodes ++ x.circuit.nodes ++ x.circuit.nodes,
      x.circuit.gates ++ firstLoopGates inputs n ++ secondLoopGates n⟩,
    x.colors ++ x.colors ++ x.colors.map (!·)⟩

private theorem gates_closed (x : Instance) :
    x.circuit.gates ⊆ (closeUnusedInputs x).circuit.gates := by
  simp only [closeUnusedInputs, List.append_assoc]
  exact List.subset_append_left _ _

private theorem color_old {colors : Bits} (i : Nat) (hi : i < colors.length) :
    color (colors ++ colors ++ colors.map (!·)) i = color colors i := by
  simp [color, List.getElem?_append_left, hi]

private theorem color_first {colors : Bits} (i : Nat) (hi : i < colors.length) :
    color (colors ++ colors ++ colors.map (!·)) (colors.length + i) = color colors i := by
  have h : colors.length + i < (colors ++ colors).length := by simp; omega
  rw [color, List.getElem?_append_left h, List.getElem?_append_right (by omega)]
  simp [color]

private theorem color_second {colors : Bits} (i : Nat) (hi : i < colors.length) :
    color (colors ++ colors ++ colors.map (!·)) (2 * colors.length + i) = !color colors i := by
  have right : (colors ++ colors).length ≤ 2 * colors.length + i := by simp; omega
  rw [color, List.getElem?_append_right right]
  have offset : 2 * colors.length + i - (colors ++ colors).length = i := by simp; omega
  rw [offset]
  simp [color, List.getElem?_map, List.getElem?_eq_getElem hi]

private theorem gate_mem_wires {gs : List Gate} {n i : Nat}
    (good : ∀ g ∈ gs, g.wellFormed n = true) {g : Gate} (member : g ∈ gs)
    (wire : i ∈ g.inputs ++ g.outputs) : i < n := by
  have h := good g member
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1 i wire

private theorem wellFormed_extend {n m : Nat} (g : Gate) (valid : g.wellFormed n = true) (bound : n ≤ m) :
    g.wellFormed m = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  exact ⟨fun i hi => (valid.1 i hi).trans_le bound, valid.2⟩

private theorem firstLoop_wellFormed (used : List Nat) {n i : Nat} (hi : i < n) :
    (firstLoopGate used n i).wellFormed (3 * n) = true := by
  have first : n + i < 3 * n := by omega
  have second : 2 * n + i < 3 * n := by omega
  have different : n ≠ 2 * n := by omega
  unfold firstLoopGate
  split
  · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, first, second, different]
  · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, first, second, different,
      (show i < 3 * n by omega), (show n ≠ 0 by omega)]

private theorem secondLoop_wellFormed {n i : Nat} (hi : i < n) :
    (secondLoopGate n i).wellFormed (3 * n) = true := by
  have first : n + i < 3 * n := by omega
  have second : 2 * n + i < 3 * n := by omega
  have diff : 2 * n ≠ n := by omega
  simp [secondLoopGate, Gate.wellFormed, Gate.inputs, Gate.outputs, first, second, diff]

private theorem flatMap_singletons {α β : Type} (xs : List α) (f : α → β) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem outputWires_first (used : List Nat) (n : Nat) :
    (firstLoopGates used n).flatMap Gate.outputs = List.range' (2 * n) n := by
  rw [List.range'_eq_map_range]
  simp only [firstLoopGates, List.flatMap_map]
  have out (i : Nat) : (firstLoopGate used n i).outputs = [2 * n + i] := by
    unfold firstLoopGate
    split <;> rfl
  simp only [out, flatMap_singletons]

private theorem outputWires_second (n : Nat) :
    (secondLoopGates n).flatMap Gate.outputs = List.range' n n := by
  rw [List.range'_eq_map_range]
  simp only [secondLoopGates, secondLoopGate, Gate.outputs, List.flatMap_map,
    flatMap_singletons]

private theorem closeNodes (x : Instance) :
    (closeUnusedInputs x).circuit.nodes.length = 3 * x.circuit.nodes.length := by
  simp only [closeUnusedInputs, List.length_append]
  omega

theorem closeUnusedInputs_valid_circuit (x : Instance) (h : x.circuit.valid = true) :
    (closeUnusedInputs x).circuit.valid = true := by
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨wellFormed, outputLength⟩, uniqueOutputs⟩ := h
  rw [closeNodes]
  let n := x.circuit.nodes.length
  have output (i : Nat) (hi : i ∈ x.circuit.outputWires) : i < n := by
    obtain ⟨g, hg, wire⟩ := List.mem_flatMap.mp hi
    exact gate_mem_wires wellFormed hg (List.mem_append_right _ wire)
  have wires : (closeUnusedInputs x).circuit.outputWires =
      x.circuit.outputWires ++ List.range' (2 * n) n ++ List.range' n n := by
    change ((x.circuit.gates ++ firstLoopGates _ n) ++ secondLoopGates n).flatMap Gate.outputs = _
    rw [List.flatMap_append, List.flatMap_append, outputWires_first, outputWires_second]
    rfl
  have length : (closeUnusedInputs x).circuit.outputWires.length = 3 * n := by
    rw [wires]
    simp only [List.length_append, List.length_range']
    omega
  refine ⟨⟨?_, length⟩, ?_⟩
  · intro g member
    change g ∈ (x.circuit.gates ++ firstLoopGates _ n) ++ secondLoopGates n at member
    rcases List.mem_append.mp member with previous | last
    · rcases List.mem_append.mp previous with old | first
      · exact wellFormed_extend g (wellFormed g old) (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp first
        exact firstLoop_wellFormed _ (List.mem_range.mp hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp last
      exact secondLoop_wellFormed (List.mem_range.mp hi)
  · have unique : (closeUnusedInputs x).circuit.outputWires.Nodup := by
      rw [wires, List.nodup_append', List.nodup_append']
      have old := List.nodup_iff_length_dedup_eq.mpr (uniqueOutputs.trans outputLength.symm)
      refine ⟨⟨old, List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
      · apply List.disjoint_left.mpr
        intro i hi hhigh
        have a := output i hi
        have b := (List.mem_range'_1.mp hhigh).1
        omega
      · apply List.disjoint_left.mpr
        intro i hi hmid
        have mid := List.mem_range'_1.mp hmid
        rcases List.mem_append.mp hi with hlo | hhigh
        · have a := output i hlo
          omega
        · have a := (List.mem_range'_1.mp hhigh).1
          omega
    exact (List.nodup_iff_length_dedup_eq.mp unique).trans length

private theorem firstLoop_inputs (used : List Nat) (n : Nat) (ports : List Nat) :
    ((ports.map (firstLoopGate used n)).flatMap Gate.inputs).Perm
      (ports.filter (fun i => !used.contains i) ++ ports.map (n + ·)) := by
  induction ports with
  | nil => rfl
  | cons i rest ih =>
    cases h : used.contains i
    · simp only [List.map_cons, List.flatMap_cons, firstLoopGate, h, Bool.false_eq_true,
        ↓reduceIte, Gate.inputs, Bool.not_false, List.filter_cons_of_pos, List.cons_append,
        List.nil_append]
      exact (List.Perm.cons i (List.Perm.cons (n + i) ih)).trans
        (List.Perm.cons i List.perm_middle.symm)
    · simp only [List.map_cons, List.flatMap_cons, firstLoopGate, h, ↓reduceIte, Gate.inputs,
        Bool.not_true, List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true,
        List.cons_append, List.nil_append]
      exact (List.Perm.cons (n + i) ih).trans List.perm_middle.symm

private theorem split_covered (used : List Nat) (n : Nat) (unique : used.Nodup)
    (bound : ∀ i ∈ used, i < n) :
    (used ++ (List.range n).filter (fun i => !used.contains i)).Perm (List.range n) := by
  have unusedNodup : ((List.range n).filter fun i => !used.contains i).Nodup :=
    List.nodup_range.filter _
  have nd : (used ++ (List.range n).filter fun i => !used.contains i).Nodup := by
    refine List.nodup_append'.mpr ⟨unique, unusedNodup, ?_⟩
    apply List.disjoint_left.mpr
    intro i hi hfree
    have notUsed := (List.mem_filter.mp hfree).2
    exact (by simpa using notUsed : i ∉ used) hi
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i < n
  · have inAll : i ∈ List.range n := List.mem_range.mpr hi
    have inside : i ∈ used ++ (List.range n).filter (fun i => !used.contains i) := by
      by_cases h : i ∈ used
      · exact List.mem_append_left _ h
      · refine List.mem_append_right _ (List.mem_filter.mpr ⟨inAll, ?_⟩)
        simp [h]
    rw [List.nodup_iff_count_eq_one.mp nd i inside,
      List.nodup_iff_count_eq_one.mp List.nodup_range i inAll]
  · have notInside : i ∉ used ++ (List.range n).filter (fun i => !used.contains i) := by
      intro h
      rcases List.mem_append.mp h with used | free
      · exact hi (bound _ used)
      · exact hi (List.mem_range.mp (List.mem_filter.mp free).1)
    rw [List.count_eq_zero_of_not_mem notInside, List.count_eq_zero_of_not_mem (by simpa using hi)]

private theorem inputWires_closed (x : Instance)
    (good : ∀ g ∈ x.circuit.gates, g.wellFormed x.circuit.nodes.length = true)
    (unique : (x.circuit.gates.flatMap Gate.inputs).Nodup) :
    let n := x.circuit.nodes.length
    ((closeUnusedInputs x).circuit.gates.flatMap Gate.inputs).Perm
      (List.range n ++ List.range' n n ++ List.range' (2 * n) n) := by
  let n := x.circuit.nodes.length
  let used := x.circuit.gates.flatMap Gate.inputs
  have originalBounds (i : Nat) (hi : i ∈ used) : i < n := by
    obtain ⟨g, hg, hgi⟩ := List.mem_flatMap.mp hi
    exact gate_mem_wires good hg (List.mem_append_left _ hgi)
  have last : (secondLoopGates n).flatMap Gate.inputs = List.range' (2 * n) n := by
    rw [List.range'_eq_map_range]
    simp only [secondLoopGates, List.flatMap_map, secondLoopGate, Gate.inputs, flatMap_singletons]
  change (((x.circuit.gates ++ firstLoopGates used n) ++ secondLoopGates n).flatMap Gate.inputs).Perm _
  rw [List.flatMap_append, List.flatMap_append, last, List.range'_eq_map_range (s := n)]
  apply List.Perm.append_right
  refine ((firstLoop_inputs used n (List.range n)).append_left used).trans ?_
  rw [← List.append_assoc]
  exact (split_covered used n unique originalBounds).append_right _

private theorem fullInputs_nodup (n : Nat) :
    (List.range n ++ List.range' n n ++ List.range' (2 * n) n).Nodup := by
  rw [List.nodup_append', List.nodup_append']
  refine ⟨⟨List.nodup_range, List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
  · apply List.disjoint_left.mpr
    intro i hi hm
    have upper := List.mem_range.mp hi
    have lower := (List.mem_range'_1.mp hm).1
    omega
  · apply List.disjoint_left.mpr
    intro i hi hm
    have lower := (List.mem_range'_1.mp hm).1
    rcases List.mem_append.mp hi with low | mid
    · have high := List.mem_range.mp low
      omega
    · have high := (List.mem_range'_1.mp mid).2
      omega

private theorem loops_permitted (used : List Nat) (n : Nat) :
    ∀ g ∈ firstLoopGates used n ++ secondLoopGates n, permitted g = true := by
  intro g h
  rcases List.mem_append.mp h with first | second
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp first
    unfold firstLoopGate
    split <;> rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp second
    rfl

private theorem loops_cross (used : List Nat) (colors : Bits) :
    ∀ g ∈ firstLoopGates used colors.length ++ secondLoopGates colors.length,
      crosses (colors ++ colors ++ colors.map (!·)) g = true := by
  intro g h
  rcases List.mem_append.mp h with first | second
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp first
    have h := List.mem_range.mp hi
    unfold firstLoopGate
    split
    · cases c : color colors i <;>
        simp [crosses, Gate.inputs, Gate.outputs, color_first i h, color_second i h, c, -List.append_assoc]
    · cases c : color colors i <;>
        simp [crosses, Gate.inputs, Gate.outputs, color_old i h, color_first i h, color_second i h, c,
          -List.append_assoc]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp second
    have h := List.mem_range.mp hi
    cases c : color colors i <;>
      simp [secondLoopGate, crosses, Gate.inputs, Gate.outputs, color_first i h, color_second i h, c,
        -List.append_assoc]

private theorem old_used_loop_degree (used : List Nat) {n v : Nat} (hv : v < n) (inUse : v ∈ used) :
    ∀ g ∈ firstLoopGates used n ++ secondLoopGates n, degreeContribution v g = 0 := by
  intro g h
  rcases List.mem_append.mp h with first | second
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp first
    have h1 : v ≠ n + i := by omega
    have h2 : v ≠ 2 * n + i := by omega
    unfold firstLoopGate
    split
    · simp [degreeContribution, Gate.inputs, Gate.outputs, h1, h2]
    · rename_i unused
      have different : v ≠ i := fun same => unused (List.contains_iff_mem.mpr (same ▸ inUse))
      simp [degreeContribution, Gate.inputs, Gate.outputs, h1, h2, different]
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp second
    have h1 : v ≠ n + i := by omega
    have h2 : v ≠ 2 * n + i := by omega
    simp [secondLoopGate, degreeContribution, Gate.inputs, Gate.outputs, h1, h2]

private theorem closed_degree (x : Instance)
    (good : ∀ g ∈ x.circuit.gates, g.wellFormed x.circuit.nodes.length = true)
    (inputUnique : ((closeUnusedInputs x).circuit.gates.flatMap Gate.inputs).Nodup)
    (outputUnique : (closeUnusedInputs x).circuit.outputWires.Nodup)
    (oldDegree : ∀ v < x.circuit.nodes.length, vertexDegree x.circuit.gates v ≤ 3) :
    ∀ v, vertexDegree (closeUnusedInputs x).circuit.gates v ≤ 3 := by
  intro v
  let n := x.circuit.nodes.length
  let used := x.circuit.gates.flatMap Gate.inputs
  let loops := firstLoopGates used n ++ secondLoopGates n
  have graph : (closeUnusedInputs x).circuit.gates = x.circuit.gates ++ loops := by
    simp only [closeUnusedInputs, loops, n, used, List.append_assoc]
  rw [graph]
  by_cases h : v ∈ used
  · obtain ⟨g, hg, inGate⟩ := List.mem_flatMap.mp h
    have vOld := gate_mem_wires good hg (List.mem_append_left _ inGate)
    have silentFold (gs : List Gate) (silent : ∀ g ∈ gs, degreeContribution v g = 0) (a : Nat) :
        gs.foldl (fun d g => d + degreeContribution v g) a = a := by
      induction gs generalizing a with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.foldl_cons, silent g (List.mem_cons_self ..), Nat.add_zero]
        exact ih (fun z hz => silent z (List.mem_cons_of_mem _ hz)) a
    have newDegree := silentFold loops (old_used_loop_degree used vOld h)
    simpa only [vertexDegree, List.foldl_append, newDegree] using oldDegree v vOld
  · unfold PureCircuit.Instance.outputWires at outputUnique
    rw [graph] at inputUnique outputUnique
    apply degree_le_of_unique_ports (outgoing := 1) (incoming := 2) inputUnique outputUnique
    · intro g hg member
      rcases List.mem_append.mp hg with old | loop
      · exact (h (List.mem_flatMap.mpr ⟨g, old, member⟩)).elim
      · rcases List.mem_append.mp loop with first | second
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp first
          unfold firstLoopGate
          split <;> simp [Gate.outputs]
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp second
          simp [secondLoopGate, Gate.outputs]
    · intro g _ _
      cases g <;> simp [Gate.inputs]

/-- Closing a bipartite degree-three circuit that uses each input at most
once yields a valid restricted instance. -/
theorem closeUnusedInputs_valid (x : Instance) (old : x.circuit.valid = true)
    (colorsWidth : x.colors.length = x.circuit.nodes.length)
    (allowed : ∀ g ∈ x.circuit.gates, permitted g = true)
    (oldCrosses : ∀ g ∈ x.circuit.gates, crosses x.colors g = true)
    (inputUnique : (x.circuit.gates.flatMap Gate.inputs).Nodup)
    (oldDegree : ∀ v < x.circuit.nodes.length, vertexDegree x.circuit.gates v ≤ 3) :
    (closeUnusedInputs x).valid = true := by
  let n := x.circuit.nodes.length
  let used := x.circuit.gates.flatMap Gate.inputs
  have facts := old
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at facts
  have newValid := closeUnusedInputs_valid_circuit x old
  have outUnique := newValid
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq] at outUnique
  have outNodup := List.nodup_iff_length_dedup_eq.mpr (outUnique.2.trans outUnique.1.2.symm)
  have inPerm := inputWires_closed x facts.1.1 inputUnique
  have inNodup := inPerm.nodup_iff.mpr (fullInputs_nodup n)
  have inLength : ((closeUnusedInputs x).circuit.gates.flatMap Gate.inputs).length = 3 * n := by
    have widths := inPerm.length_eq
    simp only [List.length_append, List.length_range, List.length_range'] at widths
    omega
  have colors : (closeUnusedInputs x).colors.length = 3 * n := by
    simp only [closeUnusedInputs, List.length_append, List.length_map, colorsWidth]
    omega
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, closeNodes]
  refine ⟨⟨⟨⟨⟨⟨newValid, colors⟩, ?_⟩, ?_⟩, inLength⟩,
    (List.nodup_iff_length_dedup_eq.mp inNodup).trans inLength⟩,
    fun v _ => closed_degree x facts.1.1 inNodup outNodup oldDegree v⟩
  · intro g hg
    change g ∈ (x.circuit.gates ++ firstLoopGates used n) ++ secondLoopGates n at hg
    rw [List.append_assoc] at hg
    exact (List.mem_append.mp hg).elim (allowed g) (loops_permitted used n g)
  · intro g hg
    change g ∈ (x.circuit.gates ++ firstLoopGates used n) ++ secondLoopGates n at hg
    rw [List.append_assoc] at hg
    rcases List.mem_append.mp hg with oldGate | added
    · have previous := oldCrosses g oldGate
      simp only [crosses, List.all_eq_true] at previous ⊢
      intro a ha b hb
      change (!(color (x.colors ++ x.colors ++ x.colors.map (!·)) a ==
        color (x.colors ++ x.colors ++ x.colors.map (!·)) b)) = true
      have aok := gate_mem_wires facts.1.1 oldGate (List.mem_append_left _ ha)
      have bok := gate_mem_wires facts.1.1 oldGate (List.mem_append_right _ hb)
      rw [color_old a (by simpa only [colorsWidth] using aok),
        color_old b (by simpa only [colorsWidth] using bok)]
      exact previous a ha b hb
    · rw [show n = x.colors.length from colorsWidth.symm] at added
      exact loops_cross used x.colors g added

/-- Drop auxiliary wires. All gates of the original circuit keep their values. -/
def restrictClosedAssignment (p : Instance × List Value) : List Value :=
  p.2.take p.1.circuit.nodes.length

theorem closeUnusedInputs_recovers (x : Instance) (old : x.circuit.valid = true)
    (values : List Value) (checked : IsSolution (closeUnusedInputs x) (.assignment values)) :
    (restrictClosedAssignment (x, values)).length = x.circuit.nodes.length ∧
      ∀ g ∈ x.circuit.gates, g.accepts (restrictClosedAssignment (x, values)) = true := by
  simp only [IsSolution, check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at checked
  have enough : x.circuit.nodes.length ≤ values.length := by rw [checked.1.2, closeNodes]; omega
  refine ⟨by simp [restrictClosedAssignment, min_eq_left enough], ?_⟩
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at old
  intro g hg
  have checkOld := checked.2 g (gates_closed x hg)
  have bound := old.1.1 g hg
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at bound
  have read (i : Nat) (hi : i ∈ g.inputs ++ g.outputs) :
      Gate.read (restrictClosedAssignment (x, values)) i = Gate.read values i := by
    simp only [Gate.read, restrictClosedAssignment, List.getElem?_take_of_lt (bound.1 i hi)]
  cases g with
  | nor a b out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using checkOld
  | and a b out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using checkOld
  | not a out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read out (by simp [Gate.inputs, Gate.outputs])] using checkOld
  | purify a l r =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read l (by simp [Gate.inputs, Gate.outputs]), read r (by simp [Gate.inputs, Gate.outputs])] using checkOld

ptime_compile closeUnusedInputs
ptime_compile restrictClosedAssignment

end TFNP.RestrictedPureCircuit
