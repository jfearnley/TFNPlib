import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Construction

/-!
# Normalization of the PureCircuit game

The sum of a player's pure payoffs is between zero and one. Only the
producing gate contributes. Each producing gate has a pure profile attaining
each endpoint, and a player with no producing gate has constant zero payoff.

## References

The normalization convention and the payoff tables appear in §4.3 of
Deligkas, Fearnley, Hollender and Melissourgos,
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PureCircuit Polymatrix

private def localPayoff (gate : Gate) (actions : Nat → Bool) (i : Nat) : Rat :=
  ((gateEdges gate).map fun edge => edge.payoff actions i).sum

private theorem localPayoff_eq_zero (gate : Gate) (actions : Nat → Bool) (i : Nat)
    (h : i ∉ gate.outputs) : localPayoff gate actions i = 0 := by
  cases gate <;> simp_all [Gate.outputs, localPayoff, gateEdges, Edge₂.incentive_payoff]

private theorem game_payoff_sum (x : RestrictedPureCircuit.Instance) (actions : Nat → Bool) (i : Nat) :
    (build x).payoff actions i = (x.circuit.gates.map (fun g => localPayoff g actions i)).sum := by
  simp only [build, TwoActionGame.payoff, List.map_flatMap]
  generalize x.circuit.gates = gates
  induction gates with
  | nil => rfl
  | cons g tail ih =>
    rw [List.flatMap_cons, List.sum_append, ih]
    rfl

private theorem not_payoff (a o : Nat) (actions : Nat → Bool) :
    localPayoff (.not a o) actions o = (notMatrix.entry (actions o) (actions a)).toRat := by
  simp [localPayoff, gateEdges, Edge₂.incentive_payoff]

private theorem and_payoff (a b o : Nat) (actions : Nat → Bool) :
    localPayoff (.and a b o) actions o =
      (andMatrix.entry (actions o) (actions a)).toRat +
      (andMatrix.entry (actions o) (actions b)).toRat := by
  simp [localPayoff, gateEdges, Edge₂.incentive_payoff]

private theorem purify_left_payoff (a l r : Nat) (distinct : l ≠ r) (actions : Nat → Bool) :
    localPayoff (.purify a l r) actions l = (purifyLeftMatrix.entry (actions l) (actions a)).toRat := by
  simp [localPayoff, gateEdges, Edge₂.incentive_payoff, distinct]

private theorem purify_right_payoff (a l r : Nat) (distinct : l ≠ r) (actions : Nat → Bool) :
    localPayoff (.purify a l r) actions r = (purifyRightMatrix.entry (actions r) (actions a)).toRat := by
  simp [localPayoff, gateEdges, Edge₂.incentive_payoff, distinct.symm]

private theorem gate_normalized (g : Gate) (permitted : RestrictedPureCircuit.permitted g = true)
    (pins : (g.inputs ++ g.outputs).Nodup) (i : Nat) (output : i ∈ g.outputs) :
    (∀ actions, 0 ≤ localPayoff g actions i ∧ localPayoff g actions i ≤ 1) ∧
      (∃ actions, localPayoff g actions i = 0) ∧ (∃ actions, localPayoff g actions i = 1) := by
  cases g with
  | nor a b o => simp [RestrictedPureCircuit.permitted] at permitted
  | not a o =>
    have eq : i = o := by simpa [Gate.outputs] using output
    subst i
    have ao : a ≠ o := by simpa [Gate.inputs, Gate.outputs] using pins
    constructor
    · intro acts
      rw [not_payoff]
      cases ha : acts a <;> cases ho : acts o <;>
        norm_num [ha, ho, notMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
    · refine ⟨⟨fun _ => false, ?_⟩, ⟨fun j => j == o, ?_⟩⟩
      · rw [not_payoff]
        rfl
      · rw [not_payoff]
        norm_num [beq_eq_false_iff_ne.mpr ao, notMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
  | and a b o =>
    have eq : i = o := by simpa [Gate.outputs] using output
    subst i
    obtain ⟨⟨_, ao⟩, bo⟩ : (a ≠ b ∧ a ≠ o) ∧ b ≠ o := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using pins
    constructor
    · intro acts
      rw [and_payoff]
      cases ha : acts a <;> cases hb : acts b <;> cases ho : acts o <;>
        norm_num [ha, hb, ho, andMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
    · refine ⟨⟨fun j => j != o, ?_⟩, ⟨fun _ => false, ?_⟩⟩
      · rw [and_payoff]
        norm_num [bne, beq_eq_false_iff_ne.mpr ao, beq_eq_false_iff_ne.mpr bo, andMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
      · rw [and_payoff]
        norm_num [andMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
  | purify a l r =>
    obtain ⟨⟨al, ar⟩, lr⟩ : (a ≠ l ∧ a ≠ r) ∧ l ≠ r := by
      simpa [Gate.inputs, Gate.outputs, List.nodup_cons, not_or] using pins
    have eq : i = l ∨ i = r := by simpa [Gate.outputs] using output
    rcases eq with rfl | rfl
    · constructor
      · intro acts
        rw [purify_left_payoff _ _ _ lr]
        cases ha : acts a <;> cases hl : acts i <;>
          norm_num [ha, hl, purifyLeftMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
      · refine ⟨⟨fun j => j == i, ?_⟩, ⟨fun _ => true, ?_⟩⟩
        · rw [purify_left_payoff _ _ _ lr]
          norm_num [beq_eq_false_iff_ne.mpr al, purifyLeftMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
        · rw [purify_left_payoff _ _ _ lr]
          rfl
    · constructor
      · intro acts
        rw [purify_right_payoff _ _ _ lr]
        cases ha : acts a <;> cases hr : acts i <;>
          norm_num [ha, hr, purifyRightMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
      · refine ⟨⟨fun j => j == i, ?_⟩, ⟨fun _ => false, ?_⟩⟩
        · rw [purify_right_payoff _ _ _ lr]
          norm_num [beq_eq_false_iff_ne.mpr ar, purifyRightMatrix, Matrix₂.entry, Rational.toRat, Rat.mkRat_eq_div]
        · rw [purify_right_payoff _ _ _ lr]
          rfl

theorem build_normalized (x : RestrictedPureCircuit.Instance) (valid : x.valid = true) :
    (build x).Normalized := by
  intro i _
  have found := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at found
  have circ := found.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at circ
  by_cases h : i ∈ x.circuit.gates.flatMap Gate.outputs
  · obtain ⟨g, member, output⟩ := List.mem_flatMap.mp h
    have good := circ.1.1 g member
    simp only [Gate.wellFormed, Bool.and_eq_true, beq_iff_eq] at good
    obtain ⟨range, lower, upper⟩ := gate_normalized g (found.1.1.1.1.2 g member)
      (List.nodup_iff_length_dedup_eq.mpr good.2) i output
    have payoff (actions : Nat → Bool) : (build x).payoff actions i = localPayoff g actions i := by
      rw [game_payoff_sum, contribution_of_output _ g member (outputs_nodup x valid) _ i
        (fun g h => localPayoff_eq_zero g actions i h) output]
    simp only [payoff]
    exact ⟨range, lower, Or.inl upper⟩
  · have constant (actions : Nat → Bool) : (build x).payoff actions i = 0 := by
      rw [game_payoff_sum]
      exact noContributions _ _ i (fun g h => localPayoff_eq_zero g actions i h) h
    simp [constant]

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE
