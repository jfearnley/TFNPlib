import TFNP.Data.Circuit.RationalTrace.Batch
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledGridColor

/-!
# One scaled trace for a full batch of grid colors

Separate copies of a linear circuit share the integer scale and modulus.
The resulting trace contains one fixed-length block per input sample.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt PTime PTime.Encoding PTime.TM

abbrev GridColorBatchInput := Circuit × Nat × Nat × Nat × List (List Nat)
private abbrev TraceInput := Circuit × List Rational × Nat × Nat

private def batchSamples (mesh : Nat) (weights : List (List Nat)) : List (List Rational) :=
  weights.map (fun w => clippedGridSample (mesh,w))

private def prepareColorBatch (input : GridColorBatchInput) : TraceInput :=
  let (c,mesh,den,modulus,weights) := input
  let samples := batchSamples mesh weights
  (batchCircuit c samples,samples.flatten,den,modulus)

private def finishColorBatch (input : GridColorBatchInput × List Int) : List Nat :=
  let ((c,mesh,den,_,weights),nums) := input
  weights.zipIdx.map fun (w,i) =>
    let block := (nums.drop (i*c.gates.length)).take c.gates.length
    displacementLabel (c,mesh,w,scaledValues den block)

def gridColorBatch (input : GridColorBatchInput) : List Nat :=
  finishColorBatch (input,evaluateScaled (prepareColorBatch input))

private theorem scaledRatMap_injective (den : Nat) (positive : 0 < den) :
    Function.Injective (fun nums : List Int => (scaledValues den nums).map Rational.toRat) := by
  simp only [scaledValues, List.map_map]
  apply List.map_injective_iff.mpr
  intro a b same
  have nonzero : (den : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  change (⟨a,den⟩ : Rational).toRat = (⟨b,den⟩ : Rational).toRat at same
  simp only [Rational.toRat_eq_div] at same
  change (a : Rat) / den = (b : Rat) / den at same
  exact_mod_cast (div_left_inj₀ nonzero).mp same

private theorem clipped_width (mesh : Nat) (weights : List Nat) :
    (clippedGridSample (mesh,weights)).length = weights.length := by
  simp only [clippedGridSample, samplePoint_length, List.length_map]

private theorem scaledBatch_eq (c : Circuit) (mesh : Nat) (weights : List (List Nat))
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates) (positive : 0 < mesh)
    (width : ∀ w ∈ weights, w.length = c.inputs.length) :
    evaluateScaled (prepareColorBatch (c,mesh,traceScale c mesh,traceModulus c mesh,weights)) =
      weights.flatMap (fun w => evaluateScaled (c,clippedGridSample (mesh,w),traceScale c mesh,traceModulus c mesh)) := by
  let samples := batchSamples mesh weights
  let den := traceScale c mesh
  let modulus := traceModulus c mesh
  let batch := batchCircuit c samples
  have widths (s : List Rational) (present : s ∈ samples) : s.length = c.inputs.length := by
    obtain ⟨w, whereW, rfl⟩ := List.mem_map.mp present
    exact (clipped_width mesh w).trans (width w whereW)
  have ready := (Bool.and_eq_true_iff.mp valid).1
  have denPositive : 0 < den := traceScale_pos c valid mesh positive
  have fits (w : List Nat) (whereW : w ∈ weights) (q : Rational)
      (present : q ∈ c.evaluate (clippedGridSample (mesh,w))) :
      ∃ z : Int, q.toRat = Rat.divInt z den ∧ 2*z.natAbs < modulus+1 :=
    linearTrace_scaled c valid linear _ ((clipped_width mesh w).trans (width w whereW))
      (clippedGridSample_unit mesh positive w) mesh positive (clippedGridSample_dvd mesh w) q present
  have portPositive (q : Rational) (present : q ∈ samples.flatten) : 0 < q.denominator := by
    obtain ⟨s,inSamples,inPort⟩ := List.mem_flatten.mp present
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp inSamples
    exact ((Rational.valid_iff _).mp ((inUnit_iff _).mp
      (List.all_eq_true.mp (clippedGridSample_unit mesh positive w) q inPort)).1).1
  have concatenated := batchCircuit_evaluate c samples widths ready
  have everyFits (q : Rational) (present : q ∈ batch.evaluate samples.flatten) :
      ∃ z : Int, q.toRat = Rat.divInt z den ∧ 2*z.natAbs < modulus+1 := by
    rw [show batch.evaluate samples.flatten = _ from concatenated] at present
    obtain ⟨s,inSamples,inTrace⟩ := List.mem_flatMap.mp present
    obtain ⟨w,whereW,rfl⟩ := List.mem_map.mp inSamples
    exact fits w whereW q inTrace
  apply scaledRatMap_injective den denPositive
  change (scaledValues den (evaluateScaled (batch,samples.flatten,den,modulus))).map Rational.toRat = _
  rw [evaluateScaled_correct batch samples.flatten den modulus denPositive portPositive
    (batchCircuit_gates_ready c samples widths ready) everyFits, concatenated]
  simp only [scaledValues, List.map_map, List.map_flatMap, samples, batchSamples, List.flatMap_map, Function.comp_def]
  apply List.flatMap_congr
  intro w whereW
  have unit := clippedGridSample_unit mesh positive w
  have wPositive (q : Rational) (present : q ∈ clippedGridSample (mesh,w)) : 0 < q.denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (List.all_eq_true.mp unit q present)).1).1
  have wReady : validGates (clippedGridSample (mesh,w)).length 0 c.gates = true := by
    rw [clipped_width, width w whereW]
    exact ready
  simpa only [scaledValues,List.map_map,Function.comp_def] using
    (evaluateScaled_correct c (clippedGridSample (mesh,w)) den modulus denPositive wPositive wReady
      (fits w whereW)).symm

private theorem scaledTick_length (ports : List Rational) (den modulus : Nat) (gates : List Gate)
    (start : List Int) :
    (gates.foldl (scaledTraceTick ports den modulus) start).length = start.length+gates.length := by
  induction gates generalizing start with
  | nil => simp
  | cons gate tail ih =>
    rw [List.foldl_cons, ih]
    simp only [scaledTraceTick, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem batch_take_block {α β : Type} (rows : List α) (f : α → List β) (k width : Nat)
    (within : k < rows.length) (constantWidth : ∀ r ∈ rows, (f r).length = width) :
    (((rows.flatMap f).drop (k*width)).take width) = f rows[k] := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => cases within
    | cons x xs =>
      have shape := constantWidth _ (List.mem_cons_self ..)
      simp only [Nat.zero_mul,List.drop_zero,List.flatMap_cons,List.getElem_cons_zero]
      rw [← shape, List.take_left]
  | succ k ih =>
    cases rows with
    | nil => cases within
    | cons x xs =>
      have shape := constantWidth _ (List.mem_cons_self ..)
      simp only [List.flatMap_cons,List.getElem_cons_succ, Nat.succ_mul]
      have frontEmpty : (f x).drop (k*width+width) = [] := by
        apply List.drop_eq_nil_iff.mpr
        rw [shape]
        omega
      rw [List.drop_append, frontEmpty, List.nil_append, shape, Nat.add_sub_cancel]
      exact ih xs (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within)
        (fun r hr => constantWidth _ (List.mem_cons_of_mem _ hr))

theorem gridColorBatch_correct (c : Circuit) (mesh : Nat) (weights : List (List Nat))
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates) (positive : 0 < mesh)
    (width : ∀ w ∈ weights, w.length = c.inputs.length) :
    gridColorBatch (c,mesh,traceScale c mesh,traceModulus c mesh,weights) =
      weights.map (fun w => gridColorWithScale (c,mesh,traceScale c mesh,traceModulus c mesh,w)) := by
  rw [gridColorBatch, scaledBatch_eq c mesh weights valid linear positive width]
  apply List.ext_getElem
  · simp only [finishColorBatch, List.length_map, List.length_zipIdx]
  · intro i left right
    have inside : i < weights.length := by simpa only [List.length_map] using right
    simp only [finishColorBatch, gridColorWithScale, List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [batch_take_block weights _ i c.gates.length inside]
    intro w _
    simp only [evaluateScaled, scaledTick_length, List.length_nil, Nat.zero_add]

ptime_compile prepareColorBatch
ptime_compile finishColorBatch

ptime_encoding gridColorBatchEncoding : GridColorBatchInput
ptime_encoding colorBatchResultEncoding : GridColorBatchInput × List Int
ptime_encoding colorBatchOutputEncoding : List Nat

set_option maxHeartbeats 1600000 in
noncomputable def gridColorBatchCertificate :
    @Certificate GridColorBatchInput (fun _ => List Nat)
      gridColorBatchEncoding (fun _ => colorBatchOutputEncoding) gridColorBatch := by
  let eval : @Certificate GridColorBatchInput (fun _ => List Int) gridColorBatchEncoding
      (fun _ => wireNumbersEncoding) (evaluateScaled ∘ prepareColorBatch) :=
    certifiedScaledEvaluation_tm_certificate.comp prepareColorBatch_tm_certificate
  let keep := Certificate.identity gridColorBatchEncoding
  let pack : PairInput gridColorBatchEncoding wireNumbersEncoding :=
    PairInput.ofCanonical colorBatchResultEncoding (by
      intro args wires
      change constructor 0 (gridColorBatchEncoding.encode args ++
        (wireNumbersEncoding.encode wires ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let joined : @Certificate (GridColorBatchInput × List Int) (fun _ => List Nat)
      (pairEncoding gridColorBatchEncoding wireNumbersEncoding) (fun _ => colorBatchOutputEncoding)
      finishColorBatch := pack.adapt finishColorBatch_tm_certificate
  exact joined.comp (PairCertificate.pair keep eval)

end TFNP.LinearFixpoint
