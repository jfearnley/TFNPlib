import TFNP.Reductions.RestrictedPureCircuitToRePolymatrix.Gadgets

/-!
# Directed degree and bipartiteness of the integer payoff gadgets

Each circuit wire is consumed by one gate and produced by one gate.
The only two-edge uses are the two inputs to AND or two outputs from
PURIFY. This gives the paper's two directed degree bounds.
-/

namespace TFNP.RestrictedPureCircuitToRePolymatrix

open PureCircuit Polymatrix
open RestrictedPureCircuitToRestrictedPolymatrixWSNE (notMatrix outputs_nodup)
open RestrictedPolymatrixWSNE (GameData)

private theorem gate_endpoints (g : Gate) (e : Edge₂) (belongs : e ∈ gateEdges g) :
    e.left ∈ g.outputs ∧ e.right ∈ g.inputs := by
  cases g with
  | nor a b o => simp [gateEdges] at belongs
  | not a o =>
    obtain rfl : e = Edge₂.incentive o a notMatrix := by simpa [gateEdges] using belongs
    simp [Edge₂.incentive, Gate.outputs, Gate.inputs]
  | and a b o =>
    have h : e = Edge₂.incentive o a favorZero ∨ e = Edge₂.incentive o b favorZero := by
      simpa [gateEdges] using belongs
    rcases h with rfl | rfl <;> simp [Edge₂.incentive, Gate.outputs, Gate.inputs]
  | purify a l r =>
    have h : e = Edge₂.incentive l a favorOne ∨ e = Edge₂.incentive r a favorZero := by
      simpa [gateEdges] using belongs
    rcases h with rfl | rfl <;> simp [Edge₂.incentive, Gate.outputs, Gate.inputs]

private theorem gate_payoffs (g : Gate) (e : Edge₂) (belongs : e ∈ gateEdges g) :
    RePolymatrix.AllowedMatrix e.leftPayoff ∧ e.rightPayoff = Matrix₂.zero := by
  have notAllowed : RePolymatrix.AllowedMatrix notMatrix := by unfold RePolymatrix.AllowedMatrix; decide
  have zeroAllowed : RePolymatrix.AllowedMatrix favorZero := by unfold RePolymatrix.AllowedMatrix; decide
  have oneAllowed : RePolymatrix.AllowedMatrix favorOne := by unfold RePolymatrix.AllowedMatrix; decide
  cases g with
  | nor a b o => simp [gateEdges] at belongs
  | not a o =>
    obtain rfl : e = Edge₂.incentive o a notMatrix := by simpa [gateEdges] using belongs
    exact ⟨notAllowed, rfl⟩
  | and a b o =>
    have h : e = Edge₂.incentive o a favorZero ∨ e = Edge₂.incentive o b favorZero := by
      simpa [gateEdges] using belongs
    rcases h with rfl | rfl <;> exact ⟨zeroAllowed, rfl⟩
  | purify a l r =>
    have h : e = Edge₂.incentive l a favorOne ∨ e = Edge₂.incentive r a favorZero := by
      simpa [gateEdges] using belongs
    rcases h with rfl | rfl
    · exact ⟨oneAllowed, rfl⟩
    · exact ⟨zeroAllowed, rfl⟩

private theorem local_arcs_nodup (g : Gate) (distinct : (g.inputs ++ g.outputs).Nodup) :
    ((gateEdges g).map RePolymatrix.arc).Nodup := by
  cases g with
  | nor a b o => simp [gateEdges]
  | not a o => simp [gateEdges]
  | and a b o =>
    have different : a ≠ b := by
      simp only [Gate.inputs, Gate.outputs, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
      exact distinct.1.1
    simp [gateEdges, RePolymatrix.arc, Edge₂.incentive, different]
  | purify a l r =>
    have different : l ≠ r := by
      simp only [Gate.inputs, Gate.outputs, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
      exact distinct.2.1
    simp [gateEdges, RePolymatrix.arc, Edge₂.incentive, different]

private theorem arcs_nodup (gates : List Gate) (distinct : ∀ g ∈ gates, (g.inputs ++ g.outputs).Nodup)
    (producer : (gates.flatMap Gate.outputs).Nodup) :
    ((gates.flatMap gateEdges).map RePolymatrix.arc).Nodup := by
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun g hg => local_arcs_nodup g (distinct g hg), ?_⟩
  refine (List.nodup_flatMap.mp producer).2.imp ?_
  intro a b disjoint
  apply List.disjoint_left.mpr
  intro pair hpa hpb
  obtain ⟨ea, ha, eqA⟩ := List.mem_map.mp hpa
  obtain ⟨eb, hb, eqB⟩ := List.mem_map.mp hpb
  have eq : ea.left = eb.left := congrArg Prod.fst (eqA.trans eqB.symm)
  exact List.disjoint_left.mp disjoint (gate_endpoints _ _ ha).1 (eq.symm ▸ (gate_endpoints _ _ hb).1)

private theorem count_arcs_le (gates : List Gate) (endpoint : Edge₂ → Nat) (wires : Gate → List Nat)
    (i : Nat) (localBound : ∀ g, (gateEdges g).countP (fun e => endpoint e == i) ≤ 2 * (wires g).count i)
    (once : (gates.flatMap wires).Nodup) :
    (gates.flatMap gateEdges).countP (fun e => endpoint e == i) ≤ 2 := by
  have pieces (gs : List Gate) :
      (gs.flatMap gateEdges).countP (fun e => endpoint e == i) ≤ 2 * (gs.flatMap wires).count i := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons, List.countP_append, List.flatMap_cons, List.count_append, Nat.mul_add]
      exact Nat.add_le_add (localBound g) ih
  exact (pieces gates).trans (by
    have one := List.nodup_iff_count.mp once i
    omega)

private theorem gate_inDegree_le (g : Gate) (i : Nat) :
    (gateEdges g).countP (·.left == i) ≤ 2 * g.outputs.count i := by
  cases g <;>
    simp only [gateEdges, Edge₂.incentive, Gate.outputs, List.count_eq_countP, List.countP_cons,
      List.countP_nil, Nat.zero_add] <;> omega

private theorem gate_outDegree_le (g : Gate) (i : Nat) :
    (gateEdges g).countP (·.right == i) ≤ 2 * g.inputs.count i := by
  cases g <;>
    simp only [gateEdges, Edge₂.incentive, Gate.inputs, List.count_eq_countP, List.countP_cons,
      List.countP_nil, Nat.zero_add] <;> omega

theorem build_wellFormed (x : RestrictedPureCircuit.Instance) (valid : x.valid = true) :
    RePolymatrix.WellFormed (⟨buildGame x, x.colors⟩ : GameData) := by
  have checked := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
  have shape := checked.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at shape
  have consumer : (x.circuit.gates.flatMap Gate.inputs).Nodup :=
    List.nodup_iff_length_dedup_eq.mpr (checked.1.2.trans checked.1.1.2.symm)
  have producer := outputs_nodup x valid
  have gateForm (g : Gate) (member : g ∈ x.circuit.gates) := shape.1.1 g member
  have distinct (g : Gate) (member : g ∈ x.circuit.gates) : (g.inputs ++ g.outputs).Nodup := by
    have form := gateForm g member
    simp only [Gate.wellFormed, Bool.and_eq_true, beq_iff_eq] at form
    exact List.nodup_iff_length_dedup_eq.mpr form.2
  refine ⟨checked.1.1.1.1.1.2, ?_, arcs_nodup _ distinct producer, ?_⟩
  · intro e member
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp member
    obtain ⟨left, right⟩ := gate_endpoints g e he
    have form := gateForm g hg
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at form
    have l := form.1 e.left (List.mem_append_right _ left)
    have r := form.1 e.right (List.mem_append_left _ right)
    have colors := checked.1.1.1.2 g hg
    simp only [RestrictedPureCircuit.crosses, List.all_eq_true, Bool.not_eq_true'] at colors
    have differs := colors _ right _ left
    have different : colorAt x.colors e.left ≠ colorAt x.colors e.right := by
      intro eq
      change (colorAt x.colors e.right == colorAt x.colors e.left) = false at differs
      rw [eq, BEq.rfl] at differs
      contradiction
    refine ⟨?_, gate_payoffs g e he⟩
    simp [Edge₂.validColors, buildGame, l, r, bne, different]
  · intro i _
    exact ⟨count_arcs_le _ Edge₂.left Gate.outputs i (fun g => gate_inDegree_le g i) producer,
      count_arcs_le _ Edge₂.right Gate.inputs i (fun g => gate_outDegree_le g i) consumer⟩

end TFNP.RestrictedPureCircuitToRePolymatrix
