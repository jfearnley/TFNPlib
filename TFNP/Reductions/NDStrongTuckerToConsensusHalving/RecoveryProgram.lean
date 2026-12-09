import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RecoveryVerdict

/-! # Compose the polynomial-time cut sampling and verdict programs -/

namespace TFNP.NDStrongTucker

open PTime.Encoding PTime.TM

private def finishCutSamples (input : CutSampleOutput) : Answer :=
  let rounded := roundClusterSamples input
  chooseSampleAnswer (findBoundarySample input, Tucker.selectCluster rounded.1 rounded.2)

private theorem samplesRecovery_eq :
    (fun input => finishCutSamples (prepareCutSamples input, readCutSamples (prepareCutSamples input))) = verifyRecovery := by
  funext input
  change chooseSampleAnswer _ = _
  rw [chooseSampleAnswer_eq]
  rcases input with ⟨gates, x, answer⟩
  cases answer with
  | invalidInstance => rfl
  | cuts cuts =>
    by_cases good : valid x = true <;> simp [prepareCutSamples, readCutSamples, verifyRecovery, good]

private noncomputable def finishCutSamplesCertificate :
    @Certificate CutSampleOutput (fun _ => Answer) cutSampleOutputEncoding
      (fun _ => Tucker.Answer.binaryEncoding) finishCutSamples := by
  let input : PairInput cutSampleVerdictEncoding Tucker.clusterPointsEncoding :=
    PairInput.ofCanonical cutSampleAnswerInputEncoding (by
      intro verdict cluster
      change constructor 0 (cutSampleVerdictEncoding.encode verdict ++ (Tucker.clusterPointsEncoding.encode cluster ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let cluster := Tucker.selectClusterCertificate.comp roundClusterSamples_tm_certificate
  exact (input.adapt chooseSampleAnswer_tm_certificate).comp (PairCertificate.pair findBoundarySample_tm_certificate cluster)

noncomputable def consensusRecovery_tm_certificate :
    @Certificate RecoveryInput (fun _ => Answer) recoveryInputEncoding (fun _ => Tucker.Answer.binaryEncoding) verifyRecovery := by
  let frame : PairInput preparedCutSamplesEncoding cutSampleListEncoding :=
    PairInput.ofCanonical cutSampleOutputEncoding (by
      intro input samples
      change constructor 0 (preparedCutSamplesEncoding.encode input ++ (cutSampleListEncoding.encode samples ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let read := (frame.adapt finishCutSamplesCertificate).comp
    (PairCertificate.pair (Certificate.identity preparedCutSamplesEncoding) sampleConsensusCuts_tm_certificate)
  exact samplesRecovery_eq ▸ read.comp prepareConsensusCutSamples_tm_certificate

end TFNP.NDStrongTucker
