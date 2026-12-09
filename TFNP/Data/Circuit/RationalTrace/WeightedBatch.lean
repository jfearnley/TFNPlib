import TFNP.Data.Circuit.RationalTrace.Batch
import TFNP.Data.Circuit.RationalTrace.WeightedEvaluation

/-! # Polynomial-time batch evaluation with checked multiplication weights -/

namespace TFNP.RationalCircuit

open PTime PTime.Encoding PTime.TM LinearFixpoint

private theorem shiftedWeight (g : Gate) (ports : Nat) (before current : List Nat)
    (ready : g.ready ports current.length = true) :
    (g.shift 0 before.length).weight (readWeight (before ++ current)) = g.weight (readWeight current) := by
  have atIndex (i : Nat) : readWeight (before ++ current) (before.length + i) = readWeight current i := by
    unfold readWeight
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  cases g <;> simp only [Gate.shift, Gate.weight, atIndex]

private theorem shiftWeight_ports (g : Gate) (p w : Nat) (read : Nat → Nat) :
    (g.shift p w).weight read = (g.shift 0 w).weight read := by cases g <;> rfl

private theorem evaluateWeights_shift (ports offset : Nat) (before current : List Nat) (gates : List Gate)
    (ready : validGates ports current.length gates = true) :
    evaluateWeights (before ++ current) (gates.map (Gate.shift offset before.length)) =
      evaluateWeights current gates := by
  induction gates generalizing current with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ready
    let w := g.weight (readWeight current)
    have remaining : validGates ports (current ++ [w]).length rest = true := by simpa using tail
    simp only [List.map_cons, evaluateWeights, shiftWeight_ports g, shiftedWeight g ports before current head,
      List.append_assoc]
    exact congrArg (w :: ·) (ih (current ++ [w]) remaining)

private theorem evaluateWeights_append (before : List Nat) (left right : List Gate) :
    evaluateWeights before (left ++ right) =
      evaluateWeights before left ++ evaluateWeights (before ++ evaluateWeights before left) right := by
  induction left generalizing before with
  | nil => simp [evaluateWeights]
  | cons g rest ih => simp [evaluateWeights, ih, List.append_assoc]

private theorem batchWeights (c : Circuit) (ready : validGates c.inputs.length 0 c.gates = true)
    (count first : Nat) (before : List Nat) (prefixLength : before.length = c.gates.length*first) :
    evaluateWeights before (batchGates c first count) = (List.replicate count (evaluateWeights [] c.gates)).flatten := by
  induction count generalizing first before with
  | zero => rfl
  | succ count ih =>
    let weights := evaluateWeights [] c.gates
    have head := evaluateWeights_shift c.inputs.length (c.inputs.length*first) before [] c.gates ready
    simp only [List.append_nil, prefixLength] at head
    have full : (before ++ weights).length = c.gates.length*(first+1) := by
      rw [List.length_append, prefixLength, show weights.length = c.gates.length from evaluateWeights_length ..,
        Nat.mul_succ]
    simp only [batchGates, List.range'_succ, List.flatMap_cons, evaluateWeights_append, head,
      List.replicate_succ, List.flatten_cons]
    exact congrArg (weights ++ ·) (ih (first+1) (before ++ weights) full)

theorem batchCircuit_checkWeights (c : Circuit) (weights : List Nat) (samples : List (List Rational))
    (checked : c.checkWeights weights = true) (width : ∀ xs ∈ samples, xs.length = c.inputs.length) :
    (batchCircuit c samples).checkWeights ((List.replicate samples.length weights).flatten) = true := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have ready := (Bool.and_eq_true_iff.mp valid).1
  obtain ⟨same, cap⟩ := c.checkedWeights weights checked
  rw [same, ← batchWeights c ready samples.length 0 [] (by simp)]
  let batch := batchCircuit c samples
  have shape : batch.inputs.length = samples.flatten.length := by
    unfold batch batchCircuit
    simp only [List.length_flatMap, List.length_flatten]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row member
    exact (width row member).symm
  have syntaxOk : batch.valid = true :=
    Bool.and_eq_true_iff.mpr ⟨shape.symm ▸ batchCircuit_gates_ready c samples width ready, rfl⟩
  apply Circuit.checkWeights_evaluated batch syntaxOk
  intro index inside
  have entries : index < (evaluateWeights [] batch.gates).length := by simpa only [evaluateWeights_length] using inside
  let value := (evaluateWeights [] batch.gates)[index]
  have member : value ∈ evaluateWeights [] batch.gates := List.getElem_mem entries
  change value ∈ evaluateWeights [] (batchGates c 0 samples.length) at member
  rw [batchWeights c ready samples.length 0 [] (by simp)] at member
  obtain ⟨row, listed, occurs⟩ := List.mem_flatten.mp member
  obtain ⟨positive, rfl⟩ := List.mem_replicate.mp listed
  obtain ⟨j, hj, equal⟩ := List.mem_iff_getElem.mp occurs
  have small := cap j ((evaluateWeights_length [] c.gates) ▸ hj)
  simp only [readWeight, List.getElem?_eq_getElem hj, Option.getD_some, equal] at small
  have batchLength : batch.gates.length = samples.length * c.gates.length := by
    unfold batch batchCircuit batchGates
    simp [List.length_flatMap]
  have originalBefore : c.gates.length ≤ batch.gates.length := by
    rw [batchLength]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right c.gates.length (show 1 ≤ samples.length by omega)
  have limit : c.weightLimit ≤ batch.weightLimit := by
    unfold Circuit.weightLimit
    exact Nat.mul_le_mul (Nat.add_le_add_right originalBefore _) (Nat.add_le_add_right originalBefore _)
  simpa only [readWeight, List.getElem?_eq_getElem entries, Option.getD_some] using small.trans limit

abbrev WeightedBatchInput := Circuit × List (List Rational)

def prepareWeightedBatch (input : WeightedBatchInput) : WeightedEvaluationInput :=
  (batchCircuit input.1 input.2, input.2.flatten)

def evaluateWeightedBatch (input : WeightedBatchInput) : List Rational :=
  evaluateWeighted (prepareWeightedBatch input)

theorem evaluateWeightedBatch_eq (c : Circuit) (weights : List Nat) (samples : List (List Rational))
    (checked : c.checkWeights weights = true) (width : ∀ xs ∈ samples, xs.length = c.inputs.length)
    (canonical : ∀ xs ∈ samples, ∀ q ∈ xs, q.valid = true) :
    evaluateWeightedBatch (c, samples) = samples.flatMap c.evaluate := by
  let batch := batchCircuit c samples
  have shape : samples.flatten.length = batch.inputs.length := by
    unfold batch batchCircuit
    simp only [List.length_flatMap, List.length_flatten]
    apply congrArg List.sum
    exact List.map_congr_left width
  have allValid (q : Rational) (h : q ∈ samples.flatten) : q.valid = true := by
    obtain ⟨row, member, inRow⟩ := List.mem_flatten.mp h
    exact canonical row member q inRow
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  change evaluateWeighted (batch, samples.flatten) = _
  rw [evaluateWeighted_eq batch samples.flatten _ (batchCircuit_checkWeights c weights samples checked width) shape allValid]
  exact batchCircuit_evaluate c samples width (Bool.and_eq_true_iff.mp valid).1

ptime_encoding weightedBatchInputEncoding : WeightedBatchInput
ptime_compile prepareWeightedBatch

noncomputable def evaluateWeightedBatchCertificate :
    @Certificate WeightedBatchInput (fun _ => List Rational) weightedBatchInputEncoding
      (fun _ => linearTraceOutputEncoding) evaluateWeightedBatch :=
  evaluateWeightedCertificate.comp prepareWeightedBatch_tm_certificate

end TFNP.RationalCircuit
