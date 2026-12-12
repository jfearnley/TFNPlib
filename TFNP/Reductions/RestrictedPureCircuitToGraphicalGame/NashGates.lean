import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Observations
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.NashScores
import TFNP.Problems.GraphicalGame.Tolerance

/-! # Recovery of each Pure-Circuit gate from an approximate Nash equilibrium -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit

structure NashWitness (width : Nat) (δ : Rat) (x : RestrictedPureCircuit.Instance) (p : Profile) : Prop where
  width_pos : 0 < width
  margin_pos : 0 < δ
  margin_le : δ ≤ 1 / 6
  enough : 2 ≤ (width : Rat) * δ^3
  valid : x.valid = true
  probabilities : p.all Polymatrix.Rational.probability = true
  equilibrium : IsEquilibrium .nash (1 / 2 - 3 * δ) (build (nashGadgets width δ, x))
    (fun i => (probabilityAt p i).toRat)

private abbrev probability (p : Profile) (i : Nat) : Rat := (probabilityAt p i).toRat

private theorem nash_decodes_zero {width δ x p} (h : NashWitness width δ x p) (node : Nat) :
    decode (nashDecoder width δ) p node = .zero ↔
      ∀ i ∈ (nashGadgets width δ).inputs node, probability p i ≤ 1 / 2 - δ := by
  rw [decoder_zero_iff (g := nashGadgets width δ) ⟨rfl, rfl⟩ p node h.probabilities
    (Rat.den_pos _) (Rat.den_pos _)]
  simp only [nashDecoder, ratEncoding_toRat]

private theorem nash_decodes_one {width δ x p} (h : NashWitness width δ x p) (node : Nat) :
    decode (nashDecoder width δ) p node = .one ↔
      ∀ i ∈ (nashGadgets width δ).inputs node, 1 / 2 + δ ≤ probability p i := by
  rw [decoder_one_iff (g := nashGadgets width δ) ⟨rfl, rfl⟩ p node h.probabilities
    (Rat.den_pos _) (Rat.den_pos _) (by simp only [nashDecoder, ratEncoding_toRat]; linarith [h.margin_pos])
    (nashGadgets_valid width δ h.width_pos).primary_pos]
  simp only [nashDecoder, ratEncoding_toRat]

private theorem biased_zero {width δ x p} (h : NashWitness width δ x p)
    {gate : Gate} (member : gate ∈ x.circuit.gates) {node : Nat} (output : node ∈ gate.outputs)
    (better : (gatePlayer (nashGadgets width δ) node gate).value (probability p) true ≤ δ)
    (worse : 1 - δ ≤ (gatePlayer (nashGadgets width δ) node gate).value (probability p) false) :
    decode (nashDecoder width δ) p node = .zero := by
  apply (nash_decodes_zero h node).mpr
  intro j replica
  exact nash_bias_zero h.margin_pos h.margin_le
    (primaryResponse (nashGadgets_valid width δ h.width_pos) h.valid h.equilibrium member output replica)
    better worse

private theorem biased_one {width δ x p} (h : NashWitness width δ x p)
    {gate : Gate} (member : gate ∈ x.circuit.gates) {node : Nat} (output : node ∈ gate.outputs)
    (better : (gatePlayer (nashGadgets width δ) node gate).value (probability p) false ≤ δ)
    (worse : 1 - δ ≤ (gatePlayer (nashGadgets width δ) node gate).value (probability p) true) :
    decode (nashDecoder width δ) p node = .one := by
  apply (nash_decodes_one h node).mpr
  intro j replica
  exact nash_bias_one h.margin_pos h.margin_le
    (primaryResponse (nashGadgets_valid width δ h.width_pos) h.valid h.equilibrium member output replica)
    better worse

private theorem population_unit {width δ x p} (h : NashWitness width δ x p) (node : Nat) :
    ∀ q ∈ population width δ (probability p) node, Polymatrix.InUnit q := by
  intro q member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact (probabilityAt_unit h.probabilities i).2

private theorem low_mean {width δ x p} (h : NashWitness width δ x p) (node : Nat)
    (low : decode (nashDecoder width δ) p node = .zero) :
    (population width δ (probability p) node).sum ≤ (1 / 2 - δ) * width := by
  have bound := sum_le_width (population width δ (probability p) node) (1 / 2 - δ) (by
    intro q member
    obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
    exact (nash_decodes_zero h node).mp low i present)
  simpa only [population_length] using bound

private theorem high_mean {width δ x p} (h : NashWitness width δ x p) (node : Nat)
    (high : decode (nashDecoder width δ) p node = .one) :
    (1 / 2 + δ) * (width : Rat) ≤ (population width δ (probability p) node).sum := by
  have bound := width_le_sum (population width δ (probability p) node) (1 / 2 + δ) (by
    intro q member
    obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
    exact (nash_decodes_one h node).mp high i present)
  simpa only [population_length] using bound

private theorem score_low {width δ x p} (h : NashWitness width δ x p) (node : Nat) (target : Rat)
    (mean : (population width δ (probability p) node).sum ≤ (target - δ / 2) * width) :
    passChance (population width δ (probability p) node) target ≤ δ / 2 := by
  apply passChance_low _ h.margin_pos (by simpa only [population_length] using h.enough) (population_unit h node)
  simpa only [population_length, sub_mul, div_mul_eq_mul_div] using mean

private theorem score_high {width δ x p} (h : NashWitness width δ x p) (node : Nat) (target : Rat)
    (mean : (target + δ / 2) * (width : Rat) ≤ (population width δ (probability p) node).sum) :
    1 - δ / 2 ≤ passChance (population width δ (probability p) node) target := by
  apply passChance_high _ h.margin_pos (by simpa only [population_length] using h.enough) (population_unit h node)
  simpa only [population_length, add_mul, div_mul_eq_mul_div] using mean

private theorem majority_low {width δ x p} (h : NashWitness width δ x p) (node : Nat)
    (low : decode (nashDecoder width δ) p node = .zero) :
    passChance (population width δ (probability p) node) (1 / 2) ≤ δ / 2 :=
  score_low h node _ ((low_mean h node low).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.margin_pos]) (Nat.cast_nonneg _)))

private theorem majority_high {width δ x p} (h : NashWitness width δ x p) (node : Nat)
    (high : decode (nashDecoder width δ) p node = .one) :
    1 - δ / 2 ≤ passChance (population width δ (probability p) node) (1 / 2) :=
  score_high h node _ ((mul_le_mul_of_nonneg_right (by linarith [h.margin_pos]) (Nat.cast_nonneg _)).trans
    (high_mean h node high))

theorem nash_gate_correct {width δ x p} (h : NashWitness width δ x p)
    (gate : Gate) (member : gate ∈ x.circuit.gates) :
    match gate with
    | .not a o => Gate.acceptsNot (decode (nashDecoder width δ) p a) (decode (nashDecoder width δ) p o) = true
    | .and a b o => Gate.acceptsAnd (decode (nashDecoder width δ) p a) (decode (nashDecoder width δ) p b)
        (decode (nashDecoder width δ) p o) = true
    | .purify a l r => Gate.acceptsPurify (decode (nashDecoder width δ) p a) (decode (nashDecoder width δ) p l)
        (decode (nashDecoder width δ) p r) = true
    | .nor .. => False := by
  let readValue := fun node => decode (nashDecoder width δ) p node
  let vote := fun node => passChance (population width δ (probability p) node) (1 / 2)
  have positive := h.margin_pos
  have small := h.margin_le
  have gateValid := source_gate_valid h.valid member
  cases gate with
  | nor a b o => simp [RestrictedPureCircuit.permitted] at gateValid
  | not a o =>
    have scores := nash_not_scores width δ (probability p) a o
    have out : o ∈ (Gate.not a o).outputs := by simp [Gate.outputs]
    change Gate.acceptsNot (readValue a) (readValue o) = true
    cases encoded : readValue a with
    | zero =>
      have low : vote a ≤ δ / 2 := majority_low h a encoded
      have result : readValue o = .one :=
        biased_one h member out (by rw [scores.1]; change vote a ≤ δ; linarith)
          (by rw [scores.2]; change 1 - δ ≤ 1 - vote a; linarith)
      rw [result]
      rfl
    | one =>
      have high : 1 - δ / 2 ≤ vote a := majority_high h a encoded
      have result : readValue o = .zero :=
        biased_zero h member out (by rw [scores.2]; change 1 - vote a ≤ δ; linarith)
          (by rw [scores.1]; change 1 - δ ≤ vote a; linarith)
      rw [result]
      rfl
    | indeterminate => rfl
  | and a b o =>
    have scores := nash_and_scores width δ (probability p) a b o
    have out : o ∈ (Gate.and a b o).outputs := by simp [Gate.outputs]
    have ua : Polymatrix.InUnit (vote a) := passChance_unit _ _ (population_unit h a)
    have ub : Polymatrix.InUnit (vote b) := passChance_unit _ _ (population_unit h b)
    have low (bound : vote a * vote b ≤ δ) : readValue o = .zero :=
      biased_zero h member out (by rw [scores.2]; exact bound)
        (by rw [scores.1]; change 1 - δ ≤ 1 - vote a * vote b; linarith)
    have high (bound : 1 - δ ≤ vote a * vote b) : readValue o = .one :=
      biased_one h member out (by rw [scores.1]; change 1 - vote a * vote b ≤ δ; linarith)
        (by rw [scores.2]; exact bound)
    have lowA (eq : readValue a = .zero) : readValue o = .zero := low
      ((mul_le_of_le_one_right ua.1 ub.2).trans ((majority_low h a eq).trans (by linarith)))
    have lowB (eq : readValue b = .zero) : readValue o = .zero := low
      ((mul_le_of_le_one_left ub.1 ua.2).trans ((majority_low h b eq).trans (by linarith)))
    have highBoth (ea : readValue a = .one) (eb : readValue b = .one) : readValue o = .one := by
      apply high
      have bound := mul_le_mul (majority_high h a ea) (majority_high h b eb)
        (show 0 ≤ 1 - δ / 2 by linarith) ua.1
      nlinarith [sq_nonneg δ]
    change Gate.acceptsAnd (readValue a) (readValue b) (readValue o) = true
    cases ea : readValue a <;> cases eb : readValue b
    all_goals first | rw [lowA ea]; rfl | rw [lowB eb]; rfl | rw [highBoth ea eb]; rfl | rfl
  | purify a l r =>
    have facts := gateValid.1
    simp only [Gate.wellFormed, Bool.and_eq_true, beq_iff_eq, ← List.nodup_iff_length_dedup_eq,
      Gate.inputs, Gate.outputs, List.cons_append, List.nil_append] at facts
    have distinct : r ≠ l := by
      have pair : (a ≠ l ∧ a ≠ r) ∧ l ≠ r := by simpa [List.nodup_cons, not_or] using facts.2
      exact pair.2.symm
    let ps := population width δ (probability p) a
    let L := 1 / 2 - δ / 2
    let H := 1 / 2 + δ / 2
    have lo := nash_purify_low_scores width δ (probability p) a l r
    have hi := nash_purify_high_scores width δ (probability p) a l r distinct
    have leftOut : l ∈ (Gate.purify a l r).outputs := by simp [Gate.outputs]
    have rightOut : r ∈ (Gate.purify a l r).outputs := by simp [Gate.outputs]
    have leftZero (low : ps.sum ≤ (L - δ / 2) * width) : readValue l = .zero := by
      have b : passChance ps L ≤ δ / 2 := score_low h a L low
      exact biased_zero h member leftOut (by rw [lo.2]; change passChance ps L ≤ δ; linarith)
        (by rw [lo.1]; change 1 - δ ≤ 1 - passChance ps L; linarith)
    have leftOne (high : (L + δ / 2) * (width : Rat) ≤ ps.sum) : readValue l = .one := by
      have b : 1 - δ / 2 ≤ passChance ps L := score_high h a L high
      exact biased_one h member leftOut (by rw [lo.1]; change 1 - passChance ps L ≤ δ; linarith)
        (by rw [lo.2]; change 1 - δ ≤ passChance ps L; linarith)
    have rightZero (low : ps.sum ≤ (H - δ / 2) * width) : readValue r = .zero := by
      have b : passChance ps H ≤ δ / 2 := score_low h a H low
      exact biased_zero h member rightOut (by rw [hi.2]; change passChance ps H ≤ δ; linarith)
        (by rw [hi.1]; change 1 - δ ≤ 1 - passChance ps H; linarith)
    have rightOne (high : (H + δ / 2) * (width : Rat) ≤ ps.sum) : readValue r = .one := by
      have b : 1 - δ / 2 ≤ passChance ps H := score_high h a H high
      exact biased_one h member rightOut (by rw [hi.1]; change 1 - passChance ps H ≤ δ; linarith)
        (by rw [hi.2]; change 1 - δ ≤ passChance ps H; linarith)
    change Gate.acceptsPurify (readValue a) (readValue l) (readValue r) = true
    cases encoded : readValue a with
    | zero =>
      have bound : ps.sum ≤ (1 / 2 - δ) * width := low_mean h a encoded
      rw [leftZero (by dsimp [L]; linarith),
        rightZero (by dsimp [H]; nlinarith [show (0 : Rat) ≤ width by positivity])]
      rfl
    | one =>
      have bound : (1 / 2 + δ) * (width : Rat) ≤ ps.sum := high_mean h a encoded
      rw [leftOne (by dsimp [L]; nlinarith [show (0 : Rat) ≤ width by positivity]),
        rightOne (by dsimp [H]; linarith)]
      rfl
    | indeterminate =>
      rcases le_total ps.sum ((1 / 2 : Rat) * width) with below | above
      · rw [rightZero (by dsimp [H]; linarith)]
        cases readValue l <;> rfl
      · rw [leftOne (by dsimp [L]; linarith)]
        rfl

end TFNP.RestrictedPureCircuitToGraphicalGame
