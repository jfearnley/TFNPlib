import TFNP.Problems.RestrictedPolymatrixWSNE.Graph
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Construction

/-! # Bipartiteness and the degree bound for the constructed game -/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PureCircuit Polymatrix

private theorem edge_endpoints (gate : Gate) (e : Edge₂) (h : e ∈ gateEdges gate) :
    e.left ∈ gate.outputs ∧ e.right ∈ gate.inputs := by
  cases gate with
  | nor _ _ _ => simp [gateEdges] at h
  | not a o =>
    have eq : e = Edge₂.incentive o a notMatrix := by simpa [gateEdges] using h
    subst e
    simp [Edge₂.incentive, Gate.outputs, Gate.inputs]
  | and a b o =>
    have eq : e = Edge₂.incentive o a andMatrix ∨ e = Edge₂.incentive o b andMatrix := by
      simpa [gateEdges] using h
    rcases eq with rfl | rfl <;> simp [Edge₂.incentive, Gate.outputs, Gate.inputs]
  | purify a l r =>
    have eq : e = Edge₂.incentive l a purifyLeftMatrix ∨
        e = Edge₂.incentive r a purifyRightMatrix := by simpa [gateEdges] using h
    rcases eq with rfl | rfl <;> simp [Edge₂.incentive, Gate.outputs, Gate.inputs]

private theorem gateDegree (gate : Gate) (permitted : RestrictedPureCircuit.permitted gate = true)
    (distinct : (gate.inputs ++ gate.outputs).Nodup) (i : Nat) :
    (gateEdges gate).countP (fun e => e.incident i) =
      RestrictedPureCircuit.degreeContribution i gate := by
  cases gate with
  | nor _ _ _ => simp [RestrictedPureCircuit.permitted] at permitted
  | not a o =>
    have ao : a ≠ o := by simpa [Gate.inputs, Gate.outputs] using distinct
    by_cases ha : i = a <;> by_cases ho : i = o <;>
      simp_all [gateEdges, Edge₂.incentive, Edge₂.incident, RestrictedPureCircuit.degreeContribution,
        Gate.inputs, Gate.outputs]
  | and a b o =>
    obtain ⟨⟨ab, ao⟩, bo⟩ : (a ≠ b ∧ a ≠ o) ∧ b ≠ o := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using distinct
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases ho : i = o <;>
      simp_all [gateEdges, Edge₂.incentive, Edge₂.incident, RestrictedPureCircuit.degreeContribution,
        Gate.inputs, Gate.outputs]
  | purify a l r =>
    obtain ⟨⟨al, ar⟩, lr⟩ : (a ≠ l ∧ a ≠ r) ∧ l ≠ r := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using distinct
    by_cases ha : i = a <;> by_cases hl : i = l <;> by_cases hr : i = r <;>
      simp_all [gateEdges, Edge₂.incentive, Edge₂.incident, RestrictedPureCircuit.degreeContribution,
        Gate.inputs, Gate.outputs]

private theorem degreeMatches (gates : List Gate) (i : Nat) (start : Nat)
    (permitted : ∀ g ∈ gates, RestrictedPureCircuit.permitted g = true)
    (distinct : ∀ g ∈ gates, (g.inputs ++ g.outputs).Nodup) :
    start + (gates.flatMap gateEdges).countP (fun e => e.incident i) =
      gates.foldl (fun count g => count + RestrictedPureCircuit.degreeContribution i g) start := by
  induction gates generalizing start with
  | nil => simp
  | cons g gates ih =>
    rw [List.flatMap_cons, List.countP_append,
      gateDegree _ (permitted g (List.mem_cons_self ..)) (distinct g (List.mem_cons_self ..)), ← Nat.add_assoc]
    exact ih _ (fun g hg => permitted g (List.mem_cons_of_mem _ hg))
      (fun g hg => distinct g (List.mem_cons_of_mem _ hg))

theorem build_validGraph (x : RestrictedPureCircuit.Instance) (valid : x.valid = true) :
    (build x).validGraph x.colors = true := by
  have h := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have form := h.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at form
  have marked := h.1.1.1.1.2
  have crosses := h.1.1.1.2
  have wf (g : Gate) (hg : g ∈ x.circuit.gates) :=
    form.1.1 g hg
  have distinct (g : Gate) (hg : g ∈ x.circuit.gates) : (g.inputs ++ g.outputs).Nodup := by
    have hg := wf g hg
    simp only [Gate.wellFormed, Bool.and_eq_true, beq_iff_eq] at hg
    exact List.nodup_iff_length_dedup_eq.mpr hg.2
  simp only [TwoActionGame.validGraph, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine ⟨⟨h.1.1.1.1.1.2, ?_⟩, ?_⟩
  · intro e member
    obtain ⟨gate, belongs, belongsEdge⟩ := List.mem_flatMap.mp member
    obtain ⟨left, right⟩ := edge_endpoints gate e belongsEdge
    have allowed := wf gate belongs
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at allowed
    have l := allowed.1 e.left (List.mem_append_right _ left)
    have r := allowed.1 e.right (List.mem_append_left _ right)
    have colors := crosses gate belongs
    simp only [RestrictedPureCircuit.crosses, List.all_eq_true, Bool.not_eq_true'] at colors
    have differs := colors _ right _ left
    have different : colorAt x.colors e.left ≠ colorAt x.colors e.right := by
      intro eq
      change (colorAt x.colors e.right == colorAt x.colors e.left) = false at differs
      rw [eq, BEq.rfl] at differs
      contradiction
    simp [Edge₂.validColors, build, l, r, bne, different]
  · intro i hi
    have degree := degreeMatches x.circuit.gates i 0 marked distinct
    change 0 + (build x).degree i = RestrictedPureCircuit.vertexDegree x.circuit.gates i at degree
    simp only [Nat.zero_add] at degree
    exact degree.trans_le (h.2 i hi)

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE
