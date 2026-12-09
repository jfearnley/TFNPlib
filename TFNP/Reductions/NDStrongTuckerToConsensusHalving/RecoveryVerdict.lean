import TFNP.Core.ConstantCertificate
import TFNP.Problems.Tucker.ClusterCertificate
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RecoveryProjection

/-! # Decode a boundary violation or a sign-covering cluster from cut samples -/

namespace TFNP.NDStrongTucker

open PTime.Encoding PTime.TM

abbrev CutSampleVerdict := Bool × Option Answer
abbrev BoundaryLabelPair := Tucker.ClusterLabels × Tucker.ClusterLabels
abbrev BoundaryLabelInput := Instance × BoundaryLabelPair

def findBoundarySample (input : CutSampleOutput) : CutSampleVerdict :=
  let (selected, x, _, _) := input.1
  (selected, (input.2.find? (sampleBoundaryBad x)).map (sampleBoundary x))

def roundClusterSamples (input : CutSampleOutput) : Tucker.ClusterInput :=
  let (_, x, layout, cuts) := input.1
  let orientation := layout.recoveryOrientation cuts
  (x, input.2.map fun sample => roundedPoint x (sample.map (orientedBit orientation)))

def chooseSampleAnswer (input : CutSampleVerdict × List Bits) : Answer :=
  if input.1.1 then input.1.2.getD (.signCluster input.2) else .invalidInstance

def scanBoundaryLabels (input : BoundaryLabelInput) : Option Answer :=
  let (x, left, right) := input
  let pairs := left.2.2.zip right.2.2
  let violation := pairs.find? fun pair =>
    Tucker.antipodalPair x pair.1.1 pair.2.1 && (pair.1.2.map Bool.not != pair.2.2)
  violation.map (fun pair => .boundaryViolation pair.1.1 pair.2.1)

theorem scanBoundaryLabels_eq (x : Instance) (samples : List Bits) :
    scanBoundaryLabels (x, Tucker.labelClusterPoints (x, roundSampleRows (x, samples)),
      Tucker.labelClusterPoints (x, roundSampleRows (x, orientSampleRows (false, samples)))) =
      (samples.find? (sampleBoundaryBad x)).map (sampleBoundary x) := by
  let normal (sample : Bits) := Tucker.labelPoint x.labeling (roundedPoint x sample)
  let mirrored (sample : Bits) := Tucker.labelPoint x.labeling (roundedPoint x (sample.map Bool.not))
  have pairs : (samples.map normal).zip (samples.map mirrored) = samples.map (fun p => (normal p, mirrored p)) := by
    induction samples with
    | nil => rfl
    | cons sample rest ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  simp only [scanBoundaryLabels, Tucker.labelClusterPoints, roundSampleRows, orientSampleRows, List.map_map, Function.comp_def]
  change (((samples.map normal).zip (samples.map mirrored)).find? _).map _ = _
  rw [pairs, List.find?_map, Option.map_map]
  rfl

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding boundaryAnswerEncoding : Option Answer
ptime_encoding boundaryLabelPairEncoding : BoundaryLabelPair
ptime_encoding boundaryLabelInputEncoding : BoundaryLabelInput
ptime_encoding cutSampleVerdictEncoding : CutSampleVerdict
ptime_encoding cutSampleAnswerInputEncoding : CutSampleVerdict × List Bits
ptime_compile scanBoundaryLabels
ptime_compile chooseSampleAnswer

theorem chooseSampleAnswer_eq (input : CutSampleOutput) :
    chooseSampleAnswer (findBoundarySample input, Tucker.selectCluster (roundClusterSamples input).1 (roundClusterSamples input).2) =
      (if input.1.1 then recoverFromSamplesChecked input.1.2.1 input.1.2.2.1 input.1.2.2.2 input.2 else .invalidInstance) := by
  rcases input with ⟨⟨selected, x, layout, cuts⟩, samples⟩
  cases selected <;> simp only [chooseSampleAnswer, findBoundarySample, roundClusterSamples, Bool.false_eq_true, ↓reduceIte]
  unfold recoverFromSamplesChecked sampleCluster
  rw [List.map_map]
  cases samples.find? (sampleBoundaryBad x) <;> rfl

private noncomputable def orientSamplesCertificate {orientation : CutSampleOutput → Bool}
    (certificate : @Certificate CutSampleOutput (fun _ => Bool) cutSampleOutputEncoding (fun _ => inferInstance) orientation) :
    @Certificate CutSampleOutput (fun _ => List Bits) cutSampleOutputEncoding (fun _ => cutSampleListEncoding)
      (fun input => orientSampleRows (orientation input, sampleRows input)) := by
  let frame : PairInput (inferInstance : BinaryEncoding Bool) cutSampleListEncoding :=
    PairInput.ofCanonical orientedSampleRowsEncoding (by
      intro orientation rows
      change constructor 0 (encodeBool orientation ++ (cutSampleListEncoding.encode rows ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  exact (frame.adapt orientSampleRows_tm_certificate).comp (PairCertificate.pair certificate sampleRows_tm_certificate)

private noncomputable def clusterInputCertificate {rows : CutSampleOutput → List Bits}
    (certificate : @Certificate CutSampleOutput (fun _ => List Bits) cutSampleOutputEncoding (fun _ => cutSampleListEncoding) rows) :
    @Certificate CutSampleOutput (fun _ => Tucker.ClusterInput) cutSampleOutputEncoding
      (fun _ => Tucker.clusterInputEncoding) (fun input => (sampleInstance input, rows input)) := by
  let frame : PairInput Tucker.Instance.binaryEncoding cutSampleListEncoding :=
    PairInput.ofCanonical Tucker.clusterInputEncoding (by
      intro x points
      change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (cutSampleListEncoding.encode points ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt (Certificate.identity Tucker.clusterInputEncoding)).comp (PairCertificate.pair sampleInstance_tm_certificate certificate)

private noncomputable def roundedSamplesCertificate {rows : CutSampleOutput → List Bits}
    (certificate : @Certificate CutSampleOutput (fun _ => List Bits) cutSampleOutputEncoding (fun _ => cutSampleListEncoding) rows) :
    @Certificate CutSampleOutput (fun _ => Tucker.ClusterInput) cutSampleOutputEncoding
      (fun _ => Tucker.clusterInputEncoding) (fun input => (sampleInstance input, roundSampleRows (sampleInstance input, rows input))) :=
  clusterInputCertificate (roundSampleRows_tm_certificate.comp (clusterInputCertificate certificate))

noncomputable def roundClusterSamples_tm_certificate :
    @Certificate CutSampleOutput (fun _ => Tucker.ClusterInput) cutSampleOutputEncoding
      (fun _ => Tucker.clusterInputEncoding) roundClusterSamples := by
  let rows := orientSamplesCertificate sampleOrientation_tm_certificate
  have eq : (fun input => (sampleInstance input, roundSampleRows (sampleInstance input,
      orientSampleRows (sampleOrientation input, sampleRows input)))) = roundClusterSamples := by
    funext input
    rcases input with ⟨⟨selected, x, layout, cuts⟩, samples⟩
    simp only [sampleInstance, roundSampleRows, orientSampleRows, sampleOrientation, sampleRows, roundClusterSamples,
      List.map_map, Function.comp_def]
  exact eq ▸ roundedSamplesCertificate rows

noncomputable def findBoundarySample_tm_certificate :
    @Certificate CutSampleOutput (fun _ => CutSampleVerdict) cutSampleOutputEncoding
      (fun _ => cutSampleVerdictEncoding) findBoundarySample := by
  let mirror := LinearFixpoint.constantCertificate cutSampleOutputEncoding (inferInstance : BinaryEncoding Bool) false
  let normal := Tucker.labelClusterPointsCertificate.comp (roundedSamplesCertificate sampleRows_tm_certificate)
  let reflected := Tucker.labelClusterPointsCertificate.comp (roundedSamplesCertificate (orientSamplesCertificate mirror))
  let pair : PairInput Tucker.clusterLabelsEncoding Tucker.clusterLabelsEncoding :=
    PairInput.ofCanonical boundaryLabelPairEncoding (by
      intro left right
      change constructor 0 (Tucker.clusterLabelsEncoding.encode left ++ (Tucker.clusterLabelsEncoding.encode right ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let source : PairInput Tucker.Instance.binaryEncoding boundaryLabelPairEncoding :=
    PairInput.ofCanonical boundaryLabelInputEncoding (by
      intro x labels
      change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (boundaryLabelPairEncoding.encode labels ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let verdict : PairInput (inferInstance : BinaryEncoding Bool) boundaryAnswerEncoding :=
    PairInput.ofCanonical cutSampleVerdictEncoding (by
      intro selected answer
      change constructor 0 (encodeBool selected ++ (boundaryAnswerEncoding.encode answer ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  let labeled := (pair.adapt (Certificate.identity boundaryLabelPairEncoding)).comp (PairCertificate.pair normal reflected)
  let checked := (source.adapt scanBoundaryLabels_tm_certificate).comp (PairCertificate.pair sampleInstance_tm_certificate labeled)
  have eq : (fun input => (sampleSelected input, scanBoundaryLabels (sampleInstance input,
      Tucker.labelClusterPoints (sampleInstance input, roundSampleRows (sampleInstance input, sampleRows input)),
      Tucker.labelClusterPoints (sampleInstance input, roundSampleRows (sampleInstance input,
        orientSampleRows (false, sampleRows input)))))) = findBoundarySample := by
    funext input
    rw [scanBoundaryLabels_eq]
    rfl
  exact eq ▸ (verdict.adapt (Certificate.identity cutSampleVerdictEncoding)).comp
    (PairCertificate.pair sampleSelected_tm_certificate checked)

end TFNP.NDStrongTucker
