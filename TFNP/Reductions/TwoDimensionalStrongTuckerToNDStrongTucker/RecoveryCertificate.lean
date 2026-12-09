import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.RecoveryPoints

/-! # Unfold the answer points and use the shared certified cluster selector -/

namespace TFNP.StrongTuckerFolding

open PTime.Encoding PTime.TM

private def decodedAnswer (input : FoldedRecoveryInput) : Tucker.Answer := input.2

private def decodedCluster (input : FoldedRecoveryInput) : Tucker.ClusterInput :=
  (input.1, match input.2 with | .signCluster points => points | _ => [])

private def chooseFoldedAnswer (input : Tucker.Answer × List Bits) : Tucker.Answer :=
  match input.1 with
  | .signCluster _ => .signCluster input.2
  | other => other

private theorem recoverFolded_staged (input : FoldedRecoveryInput) :
    let decoded := (recoveryInstance input, decodeFoldedAnswer input)
    chooseFoldedAnswer (decodedAnswer decoded, Tucker.selectCluster (decodedCluster decoded).1 (decodedCluster decoded).2) =
      recoverFolded input := by
  rcases input with ⟨x, answer⟩
  by_cases good : x.valid .strongSquare = true <;> cases answer <;>
    simp [chooseFoldedAnswer, decodedAnswer, decodedCluster, decodeFoldedAnswer, recoveryInstance, recoverFolded, good]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding foldedChoiceEncoding : Tucker.Answer × List Bits
ptime_compile decodedAnswer
ptime_compile decodedCluster
ptime_compile chooseFoldedAnswer

noncomputable def recoverFoldedTucker_tm_certificate :
    @Certificate FoldedRecoveryInput (fun _ => Tucker.Answer) foldedRecoveryEncoding
      (fun _ => Tucker.Answer.binaryEncoding) recoverFolded := by
  let recoveryFrame : PairInput Tucker.Instance.binaryEncoding Tucker.Answer.binaryEncoding :=
    PairInput.ofCanonical foldedRecoveryEncoding (by
      intro x answer
      change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (Tucker.Answer.binaryEncoding.encode answer ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let choiceFrame : PairInput Tucker.Answer.binaryEncoding Tucker.clusterPointsEncoding :=
    PairInput.ofCanonical foldedChoiceEncoding (by
      intro answer cluster
      change constructor 0 (Tucker.Answer.binaryEncoding.encode answer ++ (Tucker.clusterPointsEncoding.encode cluster ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let decoded := (recoveryFrame.adapt (Certificate.identity foldedRecoveryEncoding)).comp
    (PairCertificate.pair recoveryInstance_tm_certificate decodeFoldedAnswer_tm_certificate)
  let selected := Tucker.selectClusterCertificate.comp decodedCluster_tm_certificate
  let finish := (choiceFrame.adapt chooseFoldedAnswer_tm_certificate).comp (PairCertificate.pair decodedAnswer_tm_certificate selected)
  exact (funext recoverFolded_staged) ▸ finish.comp decoded

end TFNP.StrongTuckerFolding
