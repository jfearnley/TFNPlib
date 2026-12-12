import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Observations
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.WellSupportedScores
import TFNP.Problems.GraphicalGame.Tolerance

/-! # Recovery of each Pure-Circuit gate from a well-supported equilibrium -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit BernoulliCount
open Polymatrix (InUnit)

structure WellSupportedWitness (d : Nat) (x : RestrictedPureCircuit.Instance)
    (ε : Rat) (p : Profile) : Prop where
  copies_pos : 0 < d
  enough : ε + 2 * (1 / 2 : Rat)^d < 1
  valid : x.valid = true
  probabilities : p.all Polymatrix.Rational.probability = true
  equilibrium : IsEquilibrium .wellSupported ε (build (wsneGadgets d, x))
    (fun i => (probabilityAt p i).toRat)

private theorem wsne_decodes_zero (d : Nat) (p : Profile) (v : Nat)
    (valid : p.all Polymatrix.Rational.probability = true) :
    decode (wsneDecoder d) p v = .zero ↔
      wsneProbability d (fun i => (probabilityAt p i).toRat) v = 0 := by
  rw [decoder_zero_iff (g := wsneGadgets d) ⟨rfl, rfl⟩ p v valid (by change 0 < 1; decide) (by change 0 < 1; decide)]
  simp only [wsne_inputs, List.mem_singleton, forall_eq, wsneDecoder, Rational.toRat_zero,
    wsneProbability]
  have unit := (probabilityAt_unit valid ((wsneGadgets d).slot v 0)).2
  exact ⟨fun le => le_antisymm le unit.1, fun eq => eq.le⟩

private theorem wsne_decodes_one (d : Nat) (p : Profile) (v : Nat)
    (valid : p.all Polymatrix.Rational.probability = true) :
    decode (wsneDecoder d) p v = .one ↔
      wsneProbability d (fun i => (probabilityAt p i).toRat) v = 1 := by
  rw [decoder_one_iff (g := wsneGadgets d) ⟨rfl, rfl⟩ p v valid (by change 0 < 1; decide) (by change 0 < 1; decide)
    (by norm_num [wsneDecoder, Rational.toRat_zero, Rational.toRat_one]) (by change 0 < 1; decide)]
  simp only [wsne_inputs, List.mem_singleton, forall_eq, wsneDecoder, Rational.toRat_one,
    wsneProbability]
  have unit := (probabilityAt_unit valid ((wsneGadgets d).slot v 0)).2
  exact ⟨fun le => le_antisymm unit.2 le, fun eq => eq.ge⟩

private theorem response {d x ε p} (h : WellSupportedWitness d x ε p)
    {gate : Gate} (member : gate ∈ x.circuit.gates) {node : Nat} (output : node ∈ gate.outputs) :
    Equilibrium.holds .wellSupported ε (wsneProbability d (fun i => (probabilityAt p i).toRat) node)
      ((gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) false)
      ((gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) true) := by
  apply primaryResponse (wsneGadgets_valid d h.copies_pos) h.valid h.equilibrium member output
  simp only [wsne_inputs, List.mem_singleton]

private theorem force_zero {d x ε p} (h : WellSupportedWitness d x ε p)
    {gate : Gate} (member : gate ∈ x.circuit.gates) {node : Nat} (output : node ∈ gate.outputs)
    (better : ε <
      (gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) false -
      (gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) true) :
    decode (wsneDecoder d) p node = .zero :=
  (wsne_decodes_zero d p node h.probabilities).mpr
    (wellSupported_force_zero (probabilityAt_unit h.probabilities ((wsneGadgets d).slot node 0)).2
      (response h member output) better)

private theorem force_one {d x ε p} (h : WellSupportedWitness d x ε p)
    {gate : Gate} (member : gate ∈ x.circuit.gates) {node : Nat} (output : node ∈ gate.outputs)
    (better : ε <
      (gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) true -
      (gatePlayer (wsneGadgets d) node gate).value (fun i => (probabilityAt p i).toRat) false) :
    decode (wsneDecoder d) p node = .one :=
  (wsne_decodes_one d p node h.probabilities).mpr
    (wellSupported_force_one (probabilityAt_unit h.probabilities ((wsneGadgets d).slot node 0)).2
      (response h member output) better)

private theorem copies_pure {d x ε p} (h : WellSupportedWitness d x ε p) {node : Nat}
    (inside : node < x.circuit.nodes.length) {prob : Rat} (pure : prob = 0 ∨ prob = 1)
    (given : wsneProbability d (fun i => (probabilityAt p i).toRat) node = prob) :
    ∀ q ∈ copiedProbabilities d (fun i => (probabilityAt p i).toRat) node, q = prob := by
  intro q member
  obtain ⟨i, belongs, rfl⟩ := List.mem_map.mp member
  have atCopy := copyResponse (wsneGadgets_valid d h.copies_pos) h.equilibrium inside
    (wsne_copies_nonempty d h.copies_pos) belongs
  have epsLt : ε < 1 := by nlinarith [pow_nonneg (by norm_num : (0 : Rat) ≤ 1 / 2) d, h.enough]
  change Equilibrium.holds .wellSupported ε (probabilityAt p i).toRat
    (1 - wsneProbability d (fun j => (probabilityAt p j).toRat) node)
    (wsneProbability d (fun j => (probabilityAt p j).toRat) node) at atCopy
  rw [given] at atCopy
  rcases pure with rfl | rfl
  · apply wellSupported_force_zero (probabilityAt_unit h.probabilities i).2 atCopy
    simpa using epsLt
  · apply wellSupported_force_one (probabilityAt_unit h.probabilities i).2 atCopy
    simpa using epsLt

private theorem prod_constant (ps : List Rat) (a : Rat) (all : ∀ p ∈ ps, p = a) :
    ps.prod = a^ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, List.length_cons, pow_succ, all p List.mem_cons_self,
      ih (fun q member => all q (List.mem_cons_of_mem p member)), mul_comm]

theorem wsne_gate_correct {d x ε p} (h : WellSupportedWitness d x ε p)
    (gate : Gate) (member : gate ∈ x.circuit.gates) :
    match gate with
    | .not a o => Gate.acceptsNot (decode (wsneDecoder d) p a) (decode (wsneDecoder d) p o) = true
    | .and a b o => Gate.acceptsAnd (decode (wsneDecoder d) p a) (decode (wsneDecoder d) p b)
        (decode (wsneDecoder d) p o) = true
    | .purify a l r => Gate.acceptsPurify (decode (wsneDecoder d) p a) (decode (wsneDecoder d) p l)
        (decode (wsneDecoder d) p r) = true
    | .nor .. => False := by
  let probabilities := fun i => (probabilityAt p i).toRat
  let readValue := fun node => decode (wsneDecoder d) p node
  have zero node := wsne_decodes_zero d p node h.probabilities
  have one node := wsne_decodes_one d p node h.probabilities
  have epsLt : ε < 1 := by nlinarith [pow_nonneg (by norm_num : (0 : Rat) ≤ 1 / 2) d, h.enough]
  have gateValid := source_gate_valid h.valid member
  cases gate with
  | nor a b o => simp [RestrictedPureCircuit.permitted] at gateValid
  | not a o =>
    have scores := wsne_not_scores d probabilities a o
    have oOut : o ∈ (Gate.not a o).outputs := by simp [Gate.outputs]
    change Gate.acceptsNot (readValue a) (readValue o) = true
    cases encoded : readValue a with
    | zero =>
      have out : readValue o = .one := force_one h member oOut (by
        rw [scores.1, scores.2, (zero a).mp encoded]
        simpa using epsLt)
      rw [out]
      rfl
    | one =>
      have out : readValue o = .zero := force_zero h member oOut (by
        rw [scores.1, scores.2, (one a).mp encoded]
        simpa using epsLt)
      rw [out]
      rfl
    | indeterminate => rfl
  | and a b o =>
    have scores := wsne_and_scores d probabilities a b o
    have oOut : o ∈ (Gate.and a b o).outputs := by simp [Gate.outputs]
    have low (product : wsneProbability d probabilities a * wsneProbability d probabilities b = 0) :
        readValue o = .zero := by
      apply force_zero h member oOut
      rw [scores.1, scores.2, product]
      simpa using epsLt
    have high (product : wsneProbability d probabilities a * wsneProbability d probabilities b = 1) :
        readValue o = .one := by
      apply force_one h member oOut
      rw [scores.1, scores.2, product]
      simpa using epsLt
    change Gate.acceptsAnd (readValue a) (readValue b) (readValue o) = true
    cases encodedA : readValue a <;> cases encodedB : readValue b
    all_goals first
      | rw [low (by rw [(zero a).mp encodedA, zero_mul])]; rfl
      | rw [low (by rw [(zero b).mp encodedB, mul_zero])]; rfl
      | rw [high (by rw [(one a).mp encodedA, (one b).mp encodedB, one_mul])]; rfl
      | rfl
  | purify a l r =>
    have facts := gateValid.1
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq, ← List.nodup_iff_length_dedup_eq, Gate.inputs, Gate.outputs, List.cons_append,
      List.nil_append] at facts
    have distinct : r ≠ l := by
      have rFacts : (a ≠ l ∧ a ≠ r) ∧ l ≠ r := by
        simpa [List.nodup_cons, not_or] using facts.2
      exact rFacts.2.symm
    have inside := facts.1 a (by simp)
    let copies := copiedProbabilities d probabilities a
    let P := copies.prod
    let Q := (copies.map (fun q => 1 - q)).prod
    have lo := wsne_purify_low_scores d h.copies_pos probabilities a l r
    have hi := wsne_purify_high_scores d h.copies_pos probabilities a l r distinct
    have leftOut : l ∈ (Gate.purify a l r).outputs := by simp [Gate.outputs]
    have rightOut : r ∈ (Gate.purify a l r).outputs := by simp [Gate.outputs]
    have leftZero (gap : ε < (1 - P) - P) : readValue l = .zero := by
      apply force_zero h member leftOut
      rw [lo.1, lo.2]
      exact gap
    have leftOne (gap : ε < P - (1 - P)) : readValue l = .one := by
      apply force_one h member leftOut
      rw [lo.1, lo.2]
      exact gap
    have rightZero (gap : ε < Q - (1 - Q)) : readValue r = .zero := by
      apply force_zero h member rightOut
      rw [hi.1, hi.2]
      exact gap
    have rightOne (gap : ε < (1 - Q) - Q) : readValue r = .one := by
      apply force_one h member rightOut
      rw [hi.1, hi.2]
      exact gap
    have width : copies.length = d := copiedProbabilities_length d h.copies_pos probabilities a
    change Gate.acceptsPurify (readValue a) (readValue l) (readValue r) = true
    cases encoded : readValue a with
    | zero =>
      have all := copies_pure h inside (Or.inl rfl) ((zero a).mp encoded)
      have p0 : P = 0 := by
        change copies.prod = _
        rw [prod_constant copies 0 all, width, zero_pow h.copies_pos.ne']
      have q1 : Q = 1 := by
        change (copies.map (fun q => 1 - q)).prod = _
        rw [prod_constant _ 1 (fun q member => by
          obtain ⟨value, present, rfl⟩ := List.mem_map.mp member
          rw [all value present, sub_zero]), one_pow]
      rw [leftZero (by simpa [p0] using epsLt), rightZero (by simpa [q1] using epsLt)]
      rfl
    | one =>
      have all := copies_pure h inside (Or.inr rfl) ((one a).mp encoded)
      have p1 : P = 1 := by
        change copies.prod = _
        rw [prod_constant copies 1 all, one_pow]
      have q0 : Q = 0 := by
        change (copies.map (fun q => 1 - q)).prod = _
        rw [prod_constant _ 0 (fun q member => by
          obtain ⟨value, present, rfl⟩ := List.mem_map.mp member
          rw [all value present, sub_self]), List.length_map, width, zero_pow h.copies_pos.ne']
      rw [leftOne (by simpa [p1] using epsLt), rightOne (by simpa [q0] using epsLt)]
      rfl
    | indeterminate =>
      have unit (q : Rat) (member : q ∈ copies) : InUnit q := by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
        exact (probabilityAt_unit h.probabilities i).2
      have small := unanimous_small copies unit
      change P ≤ (1 / 2 : Rat)^copies.length ∨ Q ≤ (1 / 2 : Rat)^copies.length at small
      rw [width] at small
      rcases small with first | second
      · rw [leftZero (by linarith [h.enough])]
        rfl
      · rw [rightOne (by linarith [h.enough])]
        cases readValue l <;> rfl

end TFNP.RestrictedPureCircuitToGraphicalGame
