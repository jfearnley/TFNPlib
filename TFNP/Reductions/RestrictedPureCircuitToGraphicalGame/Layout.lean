import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Construction
import TFNP.Data.GraphicalGame.Validity

/-! # Validity and gate lookup for the graphical-game construction -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open PureCircuit GraphicalGame

def Gadgets.purifyWidth (g : Gadgets) : Nat :=
  if g.copies.isEmpty then g.primary.length else g.copies.length

structure Gadgets.Valid (g : Gadgets) : Prop where
  primary_pos : 0 < g.primary.length
  negation : g.negation.valid g.primary.length = true
  conjunction : g.conjunction.valid (g.primary.length + g.primary.length) = true
  low : g.purifyLow.valid g.purifyWidth = true
  high : g.purifyHigh.valid g.purifyWidth = true

theorem Gadgets.Valid.stride_pos {g : Gadgets} (valid : g.Valid) : 0 < g.stride :=
  valid.primary_pos.trans_le (Nat.le_add_right ..)

theorem Gadgets.slot_lt {g : Gadgets} {n node replica : Nat}
    (hn : node < n) (hr : replica < g.stride) : g.slot node replica < n * g.stride := by
  unfold Gadgets.slot
  calc
    _ < (node + 1) * g.stride := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)

theorem Gadgets.slot_div {g : Gadgets} (positive : 0 < g.stride) (node : Nat)
    {replica : Nat} (inside : replica < g.stride) : g.slot node replica / g.stride = node := by
  rw [Gadgets.slot, Nat.mul_comm node, Nat.mul_add_div positive, Nat.div_eq_of_lt inside, Nat.add_zero]

theorem Gadgets.slot_mod {g : Gadgets} (node : Nat) {replica : Nat}
    (inside : replica < g.stride) : g.slot node replica % g.stride = replica := by
  rw [Gadgets.slot, Nat.mul_comm node, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]

private theorem slot_neq {g : Gadgets} {u v a b : Nat} (positive : 0 < g.stride)
    (ha : a < g.stride) (hb : b < g.stride) (distinct : u ≠ v) :
    g.slot u a ≠ g.slot v b := by
  intro same
  apply distinct
  rw [← g.slot_div positive u ha, ← g.slot_div positive v hb, same]

@[simp] theorem Gadgets.inputs_length (g : Gadgets) (node : Nat) :
    (g.inputs node).length = g.primary.length := by simp [Gadgets.inputs]

@[simp] theorem Gadgets.purifyInputs_length (g : Gadgets) (node : Nat) :
    (g.purifyInputs node).length = g.purifyWidth := by
  unfold Gadgets.purifyInputs Gadgets.purifyWidth
  split <;> simp

private theorem primary_member {g : Gadgets} {node pin : Nat} (member : pin ∈ g.inputs node) :
    ∃ replica < g.stride, pin = g.slot node replica := by
  obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp member
  exact ⟨replica, (List.mem_range.mp inside).trans_le (Nat.le_add_right ..), rfl⟩

private theorem purify_member {g : Gadgets} {node pin : Nat} (member : pin ∈ g.purifyInputs node) :
    ∃ replica < g.stride, pin = g.slot node replica := by
  unfold Gadgets.purifyInputs at member
  split at member
  · exact primary_member member
  · obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨replica, (List.mem_range'_1.mp inside).2, rfl⟩

private theorem slots_nodup (g : Gadgets) (node : Nat) {xs : List Nat} (h : xs.Nodup) :
    (xs.map (g.slot node)).Nodup :=
  h.map (fun _ _ eq => Nat.add_left_cancel eq)

private theorem primary_nodup (g : Gadgets) (node : Nat) : (g.inputs node).Nodup :=
  slots_nodup g node List.nodup_range

private theorem purify_nodup (g : Gadgets) (node : Nat) : (g.purifyInputs node).Nodup := by
  unfold Gadgets.purifyInputs
  split
  · exact primary_nodup g node
  · exact slots_nodup g node (List.nodup_range' (step := 1) (by decide))

private theorem primary_disjoint {g : Gadgets} (valid : g.Valid) {a b : Nat} (different : a ≠ b) :
    List.Disjoint (g.inputs a) (g.inputs b) := by
  intro i ha hb
  obtain ⟨ra, ha', equalA⟩ := primary_member ha
  obtain ⟨rb, hb', equalB⟩ := primary_member hb
  exact slot_neq valid.stride_pos ha' hb' different (equalA.symm.trans equalB)

private theorem gate_nodes {n : Nat} {gate : PureCircuit.Gate} (valid : gate.wellFormed n = true) :
    (∀ i ∈ gate.inputs ++ gate.outputs, i < n) ∧ (gate.inputs ++ gate.outputs).Nodup := by
  simpa only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, ← List.nodup_iff_length_dedup_eq] using valid

theorem source_gate_valid {x : RestrictedPureCircuit.Instance} (valid : x.valid = true)
    {gate : PureCircuit.Gate} (member : gate ∈ x.circuit.gates) :
    gate.wellFormed x.circuit.nodes.length = true ∧ RestrictedPureCircuit.permitted gate = true := by
  have data := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at data
  have base := data.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at base
  exact ⟨base.1.1 gate member, data.1.1.1.1.2 gate member⟩

private theorem output_nodup {x : RestrictedPureCircuit.Instance} (valid : x.valid = true) :
    (x.circuit.gates.flatMap Gate.outputs).Nodup := by
  have data := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true] at data
  have base := data.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, PureCircuit.Instance.outputWires, Bool.and_eq_true,
    beq_iff_eq] at base
  exact List.nodup_iff_length_dedup_eq.mpr (base.2.trans base.1.2.symm)

private theorem find_gate {gates : List PureCircuit.Gate} (unique : (gates.flatMap Gate.outputs).Nodup)
    {gate : PureCircuit.Gate} (member : gate ∈ gates) {node : Nat} (output : node ∈ gate.outputs) :
    gates.find? (fun g => g.outputs.contains node) = some gate := by
  induction gates with
  | nil => simp at member
  | cons head tail ih =>
    rw [List.flatMap_cons, List.nodup_append'] at unique
    rcases List.mem_cons.mp member with rfl | later
    · simp only [List.find?_cons, List.contains_iff_mem.mpr output]
    · have absent : node ∉ head.outputs := by
        intro occurs
        exact unique.2.2 occurs (List.mem_flatMap.mpr ⟨gate, later, output⟩)
      have no : head.outputs.contains node = false :=
        Bool.eq_false_iff.mpr (fun found => absent (List.contains_iff_mem.mp found))
      simp only [List.find?_cons, no]
      exact ih unique.2.1 later

theorem build_length (g : Gadgets) (x : RestrictedPureCircuit.Instance) :
    (build (g, x)).players.length = x.circuit.nodes.length * g.stride := by
  simp [build]

theorem get_build (g : Gadgets) (x : RestrictedPureCircuit.Instance) (index : Nat)
    (inside : index < (build (g, x)).players.length) :
    (build (g, x)).players[index] = buildPlayer g x.circuit.gates index := by
  simp [build]

theorem get_build_primary {g : Gadgets} (good : g.Valid) {x : RestrictedPureCircuit.Instance}
    (valid : x.valid = true) {gate : PureCircuit.Gate} (member : gate ∈ x.circuit.gates)
    {node replica : Nat} (output : node ∈ gate.outputs) (hr : replica < g.primary.length) :
    ∃ inside : g.slot node replica < (build (g, x)).players.length,
      (build (g, x)).players[g.slot node replica] = gatePlayer g node gate := by
  have hn := (gate_nodes (source_gate_valid valid member).1).1 node (List.mem_append_right _ output)
  have replicaInside := hr.trans_le (Nat.le_add_right g.primary.length g.copies.length)
  have inside : g.slot node replica < (build (g, x)).players.length :=
    (build_length g x).symm ▸ g.slot_lt hn replicaInside
  refine ⟨inside, ?_⟩
  rw [get_build, buildPlayer, g.slot_div good.stride_pos node replicaInside,
    g.slot_mod node replicaInside, ite_eq_left hr, find_gate (output_nodup valid) member output]

theorem get_build_copy {g : Gadgets} (good : g.Valid) (x : RestrictedPureCircuit.Instance)
    {node replica : Nat} (hn : node < x.circuit.nodes.length)
    (lower : g.primary.length ≤ replica) (upper : replica < g.stride) :
    ∃ inside : g.slot node replica < (build (g, x)).players.length,
      (build (g, x)).players[g.slot node replica] = ⟨[g.slot node 0], copyingTable⟩ := by
  have inside : g.slot node replica < (build (g, x)).players.length :=
    (build_length g x).symm ▸ g.slot_lt hn upper
  refine ⟨inside, ?_⟩
  rw [get_build, buildPlayer, g.slot_div good.stride_pos node upper,
    g.slot_mod node upper, ite_eq_right (not_lt.mpr lower)]

private theorem table_default_valid (n i : Nat) : defaultPlayer.valid n i = true := by
  apply (Player.valid_iff _ _ _).mpr
  simp [defaultPlayer, PayoffTable.valid, Polymatrix.Rational.probability,
    Rational.one, Rational.valid, Rational.gcd_eq]

private theorem pinFacts {g : Gadgets} (good : g.Valid) {n u v replica : Nat}
    (hu : u < n) (different : u ≠ v) (hr : replica < g.stride) (xs : List Nat)
    (belongs : ∀ pin ∈ xs, ∃ r < g.stride, pin = g.slot u r) :
    ∀ pin ∈ xs, pin < n * g.stride ∧ pin ≠ g.slot v replica := by
  intro pin member
  obtain ⟨r, width, rfl⟩ := belongs pin member
  exact ⟨g.slot_lt hu width, slot_neq good.stride_pos width hr different⟩

private theorem gatePlayer_valid {g : Gadgets} (good : g.Valid) {n : Nat}
    {gate : PureCircuit.Gate} (gateValid : gate.wellFormed n = true)
    {v replica : Nat} (output : v ∈ gate.outputs) (inside : replica < g.stride) :
    (gatePlayer g v gate).valid (n * g.stride) (g.slot v replica) = true := by
  obtain ⟨range, distinct⟩ := gate_nodes gateValid
  cases gate with
  | nor a b out => exact table_default_valid ..
  | not input out =>
    have eq : v = out := by simpa [Gate.outputs] using output
    subst v
    have hn := range input (by simp [Gate.inputs])
    have ne : input ≠ out := by simpa [Gate.inputs, Gate.outputs, List.nodup_cons] using distinct
    apply (Player.valid_iff _ _ _).mpr
    refine ⟨pinFacts good hn ne inside _ (fun pin member => primary_member member), primary_nodup _ _, ?_⟩
    simpa only [gatePlayer, Gadgets.inputs_length] using good.negation
  | and a b out =>
    have eq : v = out := by simpa [Gate.outputs] using output
    subst v
    obtain ⟨⟨ab, ao⟩, bo⟩ : (a ≠ b ∧ a ≠ out) ∧ b ≠ out := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using distinct
    have ha := pinFacts good (range a (by simp [Gate.inputs])) ao inside (g.inputs a)
      (fun pin member => primary_member member)
    have hb := pinFacts good (range b (by simp [Gate.inputs])) bo inside (g.inputs b)
      (fun pin member => primary_member member)
    apply (Player.valid_iff _ _ _).mpr
    refine ⟨?_, List.nodup_append'.mpr ⟨primary_nodup _ _, primary_nodup _ _, primary_disjoint good ab⟩, ?_⟩
    · intro pin present
      rcases List.mem_append.mp present with first | second
      · exact ha pin first
      · exact hb pin second
    · simpa only [gatePlayer, List.length_append, Gadgets.inputs_length] using good.conjunction
  | purify input outLow outHigh =>
    have belongs : v = outLow ∨ v = outHigh := by simpa [Gate.outputs] using output
    obtain ⟨⟨al, ah⟩, _⟩ : (input ≠ outLow ∧ input ≠ outHigh) ∧ outLow ≠ outHigh := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using distinct
    have hn := range input (by simp [Gate.inputs])
    have different : input ≠ v := by rcases belongs with rfl | rfl; exact al; exact ah
    apply (Player.valid_iff _ _ _).mpr
    refine ⟨pinFacts good hn different inside _ (fun pin member => purify_member member),
      purify_nodup _ _, ?_⟩
    simp only [gatePlayer, Gadgets.purifyInputs_length]
    split
    · exact good.low
    · exact good.high

theorem build_valid {g : Gadgets} (good : g.Valid) {x : RestrictedPureCircuit.Instance}
    (valid : x.valid = true) : (build (g, x)).valid = true := by
  apply (Game.valid_player_iff _).mpr
  intro index inside
  rw [get_build, build_length]
  let node := index / g.stride
  let replica := index % g.stride
  have upper : replica < g.stride := Nat.mod_lt _ good.stride_pos
  have hn : node < x.circuit.nodes.length :=
    (Nat.div_lt_iff_lt_mul good.stride_pos).mpr (by simpa only [build_length] using inside)
  have address : g.slot node replica = index := by
    simpa only [Gadgets.slot, node, replica, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div index g.stride
  change ((if replica < g.primary.length then
      match x.circuit.gates.find? (fun (gate : PureCircuit.Gate) => gate.outputs.contains node) with
      | some gate => gatePlayer g node gate
      | none => defaultPlayer
    else ⟨[g.slot node 0], copyingTable⟩) : Player).valid (x.circuit.nodes.length * g.stride) index = true
  split
  · cases selected : x.circuit.gates.find? (fun (gate : PureCircuit.Gate) => gate.outputs.contains node) with
    | none => exact table_default_valid ..
    | some gate =>
      have member := List.mem_of_find?_eq_some selected
      have found : gate.outputs.contains node :=
        List.find?_some (p := fun g : PureCircuit.Gate => g.outputs.contains node) selected
      have output := List.contains_iff_mem.mp found
      change (gatePlayer g node gate).valid _ _ = true
      rw [← address]
      exact gatePlayer_valid good (source_gate_valid valid member).1 output upper
  · apply (Player.valid_iff _ _ _).mpr
    refine ⟨?_, by simp, ?_⟩
    · intro pin present
      have eq := List.mem_singleton.mp present
      subst pin
      refine ⟨g.slot_lt hn good.stride_pos, ?_⟩
      intro same
      have modEq := congrArg (fun j => j % g.stride) (same.trans address.symm)
      rw [g.slot_mod node good.stride_pos, g.slot_mod node upper] at modEq
      exact ‹¬replica < g.primary.length› (modEq ▸ good.primary_pos)
    · simp [copyingTable, PayoffTable.valid, Polymatrix.Rational.probability, Rational.valid,
        Rational.gcd_eq, Rational.one, Rational.zero]

end TFNP.RestrictedPureCircuitToGraphicalGame
