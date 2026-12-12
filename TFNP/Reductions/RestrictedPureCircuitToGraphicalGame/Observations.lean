import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.GadgetFamilies
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Decoded

/-! # Read the equilibrium condition for a gate's primary and copying players -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit

theorem primaryResponse {g : Gadgets} (good : g.Valid) {x : RestrictedPureCircuit.Instance}
    (valid : x.valid = true) {kind : Equilibrium} {ε : Rat} {p : Nat → Rat}
    (equilibrium : IsEquilibrium kind ε (build (g, x)) p)
    {gate : PureCircuit.Gate} (member : gate ∈ x.circuit.gates)
    {node index : Nat} (output : node ∈ gate.outputs) (primary : index ∈ g.inputs node) :
    kind.holds ε (p index) ((gatePlayer g node gate).value p false) ((gatePlayer g node gate).value p true) := by
  obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp primary
  obtain ⟨bound, row⟩ := get_build_primary good valid member output (List.mem_range.mp inside)
  have response := equilibrium _ bound
  rwa [row] at response

theorem copyResponse {g : Gadgets} (good : g.Valid) {x : RestrictedPureCircuit.Instance}
    {kind : Equilibrium} {ε : Rat} {p : Nat → Rat}
    (equilibrium : IsEquilibrium kind ε (build (g, x)) p)
    {node index : Nat} (nodeInside : node < x.circuit.nodes.length)
    (copies : g.copies.isEmpty = false) (copy : index ∈ g.purifyInputs node) :
    kind.holds ε (p index)
      (1 - p (g.slot node 0)) (p (g.slot node 0)) := by
  simp only [Gadgets.purifyInputs, copies] at copy
  obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp copy
  obtain ⟨lower, upper⟩ := List.mem_range'_1.mp inside
  obtain ⟨bound, row⟩ := get_build_copy good x nodeInside lower upper
  have response := equilibrium _ bound
  rw [row] at response
  simpa only [Player.value, copyingTable, List.map_cons, List.map_nil, PayoffTable.value,
    Rational.toRat_zero, Rational.toRat_one, Bool.false_eq_true, ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero] using response

theorem unitOnInputs {g : Gadgets} {x : RestrictedPureCircuit.Instance}
    {node : Nat} (hn : node < x.circuit.nodes.length) {p : Nat → Rat}
    (unit : ∀ j < (build (g, x)).players.length, Polymatrix.InUnit (p j)) :
    ∀ i ∈ g.inputs node, Polymatrix.InUnit (p i) := by
  intro i member
  obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp member
  apply unit
  rw [build_length]
  exact g.slot_lt hn ((List.mem_range.mp inside).trans_le (Nat.le_add_right ..))

theorem unitOnCopies {g : Gadgets} {x : RestrictedPureCircuit.Instance}
    {node : Nat} (hn : node < x.circuit.nodes.length) {p : Nat → Rat}
    (unit : ∀ j < (build (g, x)).players.length, Polymatrix.InUnit (p j)) :
    ∀ i ∈ g.purifyInputs node, Polymatrix.InUnit (p i) := by
  unfold Gadgets.purifyInputs
  split
  · exact unitOnInputs hn unit
  · intro i member
    obtain ⟨replica, inside, rfl⟩ := List.mem_map.mp member
    apply unit
    rw [build_length]
    exact g.slot_lt hn (List.mem_range'_1.mp inside).2

end TFNP.RestrictedPureCircuitToGraphicalGame
