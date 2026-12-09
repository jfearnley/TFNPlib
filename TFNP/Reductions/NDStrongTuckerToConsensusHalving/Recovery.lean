import TFNP.Reductions.NDStrongTuckerToConsensusHalving.FeedbackWitness

/-! # Recovering an ND-Strong Tucker solution from the cut list -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def Layout.sampleCopies (layout : Layout) (cuts : List Rational) : List Bits :=
  (List.range layout.copies).map fun copy => layout.samples copy cuts

def sampleBoundary (x : Instance) (sample : Bits) : Answer :=
  .boundaryViolation (roundedPoint x sample) (roundedPoint x (sample.map Bool.not))

def sampleBoundaryBad (x : Instance) (sample : Bits) : Bool :=
  let p := roundedPoint x sample
  let q := roundedPoint x (sample.map Bool.not)
  Tucker.antipodalPair x p q && !(Tucker.oppositeLabels x .strong p q)

theorem sampleBoundaryBad_eq {x : Instance} (good : valid x = true) (sample : Bits) :
    sampleBoundaryBad x sample = check (x, sampleBoundary x sample) := by
  let p := roundedPoint x sample
  let q := roundedPoint x (sample.map Bool.not)
  have ⟨shape, circuit⟩ := Bool.and_eq_true_iff.mp good
  have hp := roundedPoint_valid good sample
  have hq := roundedPoint_valid good (sample.map Bool.not)
  have wp := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1
  have wq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hq).1
  change p.length = x.labeling.inputWidth at wp
  change q.length = x.labeling.inputWidth at wq
  have cutoff : (Tucker.Answer.boundaryViolation p q).encodedLength ≤ x.cutoff := by
    simp only [Tucker.Answer.encodedLength, Tucker.Instance.cutoff, wp, wq]
    nlinarith
  change (Tucker.antipodalPair x p q && !(Tucker.oppositeLabels x .strong p q)) =
    (validShape x && Tucker.checkWith .strong (x, .boundaryViolation p q))
  change Tucker.pointValid x p = true at hp
  change Tucker.pointValid x q = true at hq
  simp [shape, circuit, Tucker.checkWith, cutoff, hp, hq]

def Layout.inputCutCount (layout : Layout) (cuts : List Rational) : Nat :=
  cuts.countP fun p => !p.le Rational.zero && !((⟨Int.ofNat layout.inputLength, layout.length⟩ : Rational).le p)

def Layout.recoveryOrientation (layout : Layout) (cuts : List Rational) : Bool :=
  if layout.inputCutCount cuts == layout.dimensions then layout.dimensions % 2 == 0 else true

def Layout.recoverySamples (layout : Layout) (cuts : List Rational) : List Bits :=
  (layout.sampleCopies cuts).map (List.map (orientedBit (layout.recoveryOrientation cuts)))

def recoverFromSamples (x : Instance) (layout : Layout) (cuts : List Rational) (samples : List Bits) : Answer :=
  let boundary := (samples.map (sampleBoundary x)).find? (fun a => check (x, a))
  let oriented := samples.map (List.map (orientedBit (layout.recoveryOrientation cuts)))
  boundary.getD (sampleCluster x oriented)

def recoverFromSamplesChecked (x : Instance) (layout : Layout) (cuts : List Rational) (samples : List Bits) : Answer :=
  match samples.find? (sampleBoundaryBad x) with
  | some sample => sampleBoundary x sample
  | none => sampleCluster x (samples.map (List.map (orientedBit (layout.recoveryOrientation cuts))))

theorem recoverFromSamplesChecked_eq {x : Instance} (good : valid x = true) (layout : Layout) (cuts : List Rational)
    (samples : List Bits) : recoverFromSamplesChecked x layout cuts samples = recoverFromSamples x layout cuts samples := by
  unfold recoverFromSamplesChecked recoverFromSamples
  rw [List.find?_map]
  rw [show (fun a => check (x, a)) ∘ (sampleBoundary x) = sampleBoundaryBad x from
    funext fun b => (sampleBoundaryBad_eq good b).symm]
  cases samples.find? (sampleBoundaryBad x) <;> rfl

def recoverSamples (x : Instance) (layout : Layout) (cuts : List Rational) : Answer :=
  recoverFromSamples x layout cuts (layout.sampleCopies cuts)

private theorem Layout.inputCutCount_eq {layout : Layout} {cuts : List Rational} (positive : 0 < layout.length)
    (ordered : orderedCuts Rational.zero cuts = true) :
    layout.inputCutCount cuts = (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) := by
  let right : Rational := ⟨Int.ofNat layout.inputLength, layout.length⟩
  have rightPos : 0 < right.denominator := positive
  have scale : (0 : Rat) < layout.length := by exact_mod_cast positive
  have boundary : right.toRat = (layout.inputLength : Rat) / layout.length := by
    rw [Rational.toRat_eq_div]
    simp [right]
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  rw [Layout.inputCutCount, Layout.scaleCuts, List.countP_map]
  apply List.countP_congr
  intro p member
  have pPos := den p (List.mem_append_left _ member)
  change (!p.le Rational.zero && !right.le p) = true ↔
    (CutSection.contains (0, layout.inputLength) (p.toRat * layout.length)) = true
  simp only [Bool.and_eq_true, Bool.not_eq_true', CutSection.contains, decide_eq_true_eq, Nat.cast_zero]
  rw [← Bool.not_eq_true, ← Bool.not_eq_true]
  rw [Rational.le_iff_of_pos pPos (by decide : 0 < Rational.zero.denominator), Rational.le_iff_of_pos rightPos pPos,
    Rational.toRat_zero, boundary, not_le, not_le, lt_div_iff₀ scale]
  rw [mul_pos_iff_of_pos_right scale]

private theorem disagreement_oriented (orientation : Bool) (a b : Bits) :
    disagreements (a.map (orientedBit orientation)) (b.map (orientedBit orientation)) = disagreements a b := by
  induction a generalizing b with
  | nil => simp [disagreements]
  | cons bit rest ih =>
    cases b with
    | nil => simp [disagreements]
    | cons c others =>
      have tailEq := ih others
      cases orientation <;> cases bit <;> cases c <;> simp_all [disagreements, orientedBit]

private theorem orientedBit_twice (orientation bit : Bool) : orientedBit orientation (orientedBit orientation bit) = bit := by
  cases orientation <;> cases bit <;> rfl

private theorem sampleRows_fit {layout : Layout} {x : Instance} (dimensions : layout.dimensions = x.bounds.length)
    (copy : Nat) (cuts : List Rational) : (layout.samples copy cuts).length = (sampleAxes x).length := by
  simp [layout.sample_length, sampleAxes_length, Layout.rowLength, rowWidth, dimensions]

theorem recoverSamples_correct {x : Instance} {circuit : BooleanCircuit} {epsilon : Rational} {cuts : List Rational}
    (good : valid x = true) (circuitValid : circuit.valid = true)
    (width : circuit.inputWidth = (sampleAxes x).length)
    (outputsCount : circuit.outputWidth = x.bounds.length)
    (computes : ∀ bits, bits.length = (sampleAxes x).length → circuit.eval bits = roundedLabel (x, bits))
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5)
    (ordered : orderedCuts Rational.zero cuts = true)
    (count : cuts.length ≤ (constructionAgents x.bounds.length
      (simulatedCircuit x.bounds.length circuit).1 (simulatedCircuit x.bounds.length circuit).2).length)
    (balance : ∀ a ∈ constructionAgents x.bounds.length
      (simulatedCircuit x.bounds.length circuit).1 (simulatedCircuit x.bounds.length circuit).2, balanced epsilon cuts a = true) :
    IsSolution x (recoverSamples x ⟨x.bounds.length, (simulatedCircuit x.bounds.length circuit).1.length⟩ cuts) := by
  let sim := simulatedCircuit x.bounds.length circuit
  let layout : Layout := ⟨x.bounds.length, sim.1.length⟩
  let samples := layout.sampleCopies cuts
  let boundary := (samples.map (sampleBoundary x)).find? (fun a => check (x, a))
  let recovered := layout.recoverySamples cuts
  change IsSolution x (boundary.getD (sampleCluster x recovered))
  cases selected : boundary with
  | some answer =>
    change check (x, answer) = true
    exact List.find?_some (p := fun a => check (x, a)) selected
  | none =>
    obtain ⟨shape, _⟩ := Bool.and_eq_true_iff.mp good
    have dims : 2 ≤ layout.dimensions := of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1
    have positive : 0 < x.bounds.length := by exact Nat.zero_lt_of_lt dims
    have dimEq : layout.dimensions = x.bounds.length := rfl
    have booleans : circuit.inputWidth = x.bounds.length * (Layout.rowLength ⟨x.bounds.length, 0⟩) :=
      width.trans (sampleAxes_length x)
    have ⟨topological, outputFits⟩ := simulatedCircuit_fits positive circuitValid booleans
    have allOutputs : sim.2.length = layout.dimensions := (simulatedCircuit_outputs _ _).trans outputsCount
    have lengthPositive : 0 < layout.length := by
      have r := rowResolution_pos layout.dimensions
      have c : 0 < layout.copies := Nat.mul_pos (by decide : 0 < 3) positive
      have l : 0 < layout.rowLength := Nat.mul_pos (by decide : 0 < 7) r
      exact (Nat.mul_pos (Nat.mul_pos positive l) c).trans_le (Nat.le_add_right ..)
    have limit : cuts.length ≤ layout.copies * (2 * layout.gates) + layout.dimensions := by
      rw [constructionAgents_count, allOutputs] at count
      refine count.trans_eq ?_
      simp only [Layout.copies, layout]
      ring
    have found (copy : Nat) (fits : copy < layout.copies) :
        ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true :=
      circuitSections_have_cut copy fits topological epsilonPos small ordered balance
    have mandatory (copy : Nat) (fits : copy < layout.copies) := layout.circuit_mandatoryCuts (found copy fits)
    have many := layout.reliableCopies_count mandatory limit
    have input := layout.inputCutBudget mandatory limit
    have sampleSized (copy : Nat) := sampleRows_fit dimEq copy cuts
    have sampleMem (copy : Nat) (fits : copy < layout.copies) : layout.samples copy cuts ∈ samples :=
      List.mem_map_of_mem (List.mem_range.mpr fits)
    have reflect (copy : Nat) (fits : copy < layout.copies)
        (spare : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) < layout.dimensions) :
        roundedLabel (x, (layout.samples copy cuts).map Bool.not) = (roundedLabel (x, layout.samples copy cuts)).map Bool.not := by
      by_contra violated
      have edge := layout.samples_on_boundary dimEq lengthPositive ordered spare copy fits
      have answer := reflectedSample_solution good (sampleSized copy) edge (Ne.symm violated)
      have belongs : sampleBoundary x (layout.samples copy cuts) ∈ samples.map (sampleBoundary x) :=
        List.mem_map_of_mem (sampleMem copy fits)
      exact (List.find?_eq_none.mp selected) _ belongs answer
    let phase := layout.recoveryOrientation cuts
    let sample (copy : Nat) := (layout.samples copy cuts).map (orientedBit phase)
    have recoveredMem (copy : Nat) (fits : copy < layout.copies) : sample copy ∈ recovered :=
      List.mem_map_of_mem (sampleMem copy fits)
    have physical {copy axis : Nat} (reliable : copy ∈ layout.reliableCopies cuts) (fits : axis < layout.dimensions) :
        signedUnit (layout.gatePosition copy (sim.2[axis]?.getD 0) + 1) (layout.scaleCuts cuts) =
          signValue phase * signValue (Tucker.signAt x (roundedPoint x (sample copy)) axis) := by
      have copyFits := List.mem_range.mp (List.mem_filter.mp reliable).1
      let output := sim.2[axis]?.getD 0
      have axisFits : axis < sim.2.length := allOutputs ▸ fits
      have port : sim.2[axis]? = some sim.2[axis] := List.getElem?_eq_getElem axisFits
      have outputMem : output ∈ sim.2 := by simp only [output, port, Option.getD_some, List.getElem_mem]
      have gateFits : output < layout.gates := outputFits _ outputMem
      have ready (gate : SimulatedGate) (i : Nat) (member : (gate, i) ∈ sim.1.zipIdx) :
          i < layout.gates ∧ gate.Fits layout i ∧ balanced epsilon cuts (layout.gateAgent copy i gate) = true := by
        refine ⟨(List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp member)).1,
          topological gate i member, balance _ ?_⟩
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨copy, List.mem_range.mpr copyFits,
          List.mem_flatMap.mpr ⟨(gate, i), member, List.mem_cons_self⟩⟩
      let values := simulateGates (layout.orientedSample copy cuts) [] sim.1
      have size : values.length = layout.gates := by
        have measured (seen : Bits) (gates : List SimulatedGate) :
            (simulateGates (layout.orientedSample copy cuts) seen gates).length = seen.length + gates.length := by
          induction gates generalizing seen with
          | nil => simp [simulateGates]
          | cons _ _ ih => simp only [simulateGates, ih, List.length_append, List.length_cons, List.length_nil]; omega
        simpa only [values, List.length_nil, Nat.zero_add] using measured [] sim.1
      have value := layout.simulate_reliable_copy reliable epsilonPos small ordered (found copy copyFits) sim.1 ready output
        (size.symm ▸ gateFits)
      have outs := simulatedCircuit_eval (copy := copy) (cuts := cuts) positive circuitValid booleans
      have orientedSize : (layout.orientedBits copy cuts).length = (sampleAxes x).length := by
        simpa only [Layout.orientedBits, List.length_map] using sampleSized copy
      change sim.2.map (fun i => values[i]?.getD false) = circuit.eval (layout.orientedBits copy cuts) at outs
      have read := congrArg (fun bits : Bits => bits[axis]?.getD false) outs
      simp only [List.getElem?_map, port, Option.map_some, Option.getD_some] at read
      have outputEq : output = sim.2[axis] := by simp only [output, port, Option.getD_some]
      rw [← outputEq] at read
      change values[output]?.getD false = (circuit.eval (layout.orientedBits copy cuts))[axis]?.getD false at read
      rw [computes _ orientedSize] at read
      change signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts) = _
      rw [value, read]
      by_cases full : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) = layout.dimensions
      · have uniform := layout.orientation_of_full_budget copyFits lengthPositive ordered mandatory limit full
        have eq : layout.copyOrientation copy cuts = phase := by
          simpa only [phase, Layout.recoveryOrientation, layout.inputCutCount_eq lengthPositive ordered, full, BEq.rfl,
            ↓reduceIte] using uniform
        simp only [Layout.orientedBits, eq, sample, roundedLabel, Tucker.signAt]
      · have spare := lt_of_le_of_ne input full
        have phaseTrue : phase = true := by
          simp [phase, Layout.recoveryOrientation, layout.inputCutCount_eq lengthPositive ordered, full]
        cases orientation : layout.copyOrientation copy cuts with
        | true => simp [phaseTrue, sample, Layout.orientedBits, orientation, roundedLabel, Tucker.signAt]
        | false =>
          have flipped : layout.orientedBits copy cuts = (layout.samples copy cuts).map Bool.not := by
            simp [Layout.orientedBits, orientation, orientedBit]
          have index : axis < (roundedLabel (x, layout.samples copy cuts)).length := by
            rw [roundedLabel, BooleanCircuit.eval_length]
            have wellFormed := (Bool.and_eq_true_iff.mp good).2
            simp only [Tucker.Instance.valid, Bool.and_eq_true, beq_iff_eq] at wellFormed
            exact wellFormed.2.symm ▸ fits
          have sampleRaw : sample copy = layout.samples copy cuts := by
            change (layout.samples copy cuts).map (orientedBit phase) = _
            rw [phaseTrue, show orientedBit true = id from funext (fun _ => rfl), List.map_id]
          rw [flipped, reflect copy copyFits spare, phaseTrue, sampleRaw]
          change signValue false * signValue (((roundedLabel (x, layout.samples copy cuts)).map Bool.not)[axis]?.getD false) =
            1 * signValue ((roundedLabel (x, layout.samples copy cuts))[axis]?.getD false)
          rw [List.getElem?_map, List.getElem?_eq_getElem index, Option.map_some, Option.getD_some, Option.getD_some, one_mul]
          exact signValue_oriented false _
    change IsSolution x (sampleCluster x recovered)
    apply sampleCluster_solution good recovered
    · intro p mem
      obtain ⟨raw, original, rfl⟩ := List.mem_map.mp mem
      obtain ⟨copy, _, rfl⟩ := List.mem_map.mp original
      simpa only [List.length_map] using sampleSized copy
    · intro p hp q hq i idx
      obtain ⟨rawA, memA, rfl⟩ := List.mem_map.mp hp
      obtain ⟨rawB, memB, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp memA
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp memB
      change i < layout.dimensions at idx
      have w : layout.rowLength = rowWidth x := rfl
      rw [← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take, disagreement_oriented,
        ← w, layout.read_sampleRow a i cuts idx, layout.read_sampleRow b i cuts idx]
      exact layout.sampleRow_disagreements (List.mem_range.mp ha) (List.mem_range.mp hb) idx ordered input
    · apply (Tucker.coversSigns_iff x _).mpr
      intro axis axisFits sign
      let output := sim.2[axis]?.getD 0
      have index : axis < sim.2.length := allOutputs ▸ axisFits
      have outputMem : output ∈ sim.2 := by simp [output, List.getElem?_eq_getElem index]
      have lower (copy : Nat) (rel : copy ∈ layout.reliableCopies cuts) := physical rel axisFits
      have pure (copy : Nat) (rel : copy ∈ layout.reliableCopies cuts) :
          ∃ bit, signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts) = signValue bit :=
        ⟨_, (lower copy rel).trans (signValue_mul_orientation _ _)⟩
      have agentBalance := balance (layout.feedbackAgent output) (by
        apply List.mem_append_right
        exact List.mem_map_of_mem outputMem)
      obtain ⟨copy, rel, witness⟩ := layout.feedbackWitness positive (outputFits _ outputMem) epsilonPos small
        ordered many pure agentBalance (orientedBit phase sign)
      have signEq := signValue_injective ((signValue_mul_orientation _ _).symm.trans ((lower copy rel).symm.trans witness))
      have original := congrArg (orientedBit phase) signEq
      simp only [orientedBit_twice] at original
      exact ⟨roundedPoint x (sample copy),
        List.mem_map_of_mem (recoveredMem copy (List.mem_range.mp (List.mem_filter.mp rel).1)), original⟩

end TFNP.NDStrongTucker
