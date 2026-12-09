import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoveryFinishCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoveryRouting
import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoveryVertexCertificate

/-! # The polynomial-time OPDC answer map -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding PTime.TM

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private noncomputable def recoveryVerticesCertificate :
    @Certificate RecoveryInput (fun _ => RecoveryVertices) recoveryEncoding
      (fun _ => recoveryVerticesEncoding) recoveryVertices := by
  let frame : PairInput recoveryVertexEncoding recoveryVertexEncoding :=
    PairInput.ofCanonical recoveryVerticesEncoding (by
      intro v w
      change constructor 0 (recoveryVertexEncoding.encode v ++ (recoveryVertexEncoding.encode w ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt (Certificate.identity recoveryVerticesEncoding)).comp
    (PairCertificate.pair (decodeOPDCVertex_tm_certificate.comp readFirstOPDCRecoveryWire_tm_certificate)
      (decodeOPDCVertex_tm_certificate.comp readSecondOPDCRecoveryWire_tm_certificate))

private def decodedRecoveryFrame : PairInput recoveryEncoding recoveryVerticesEncoding :=
  PairInput.ofCanonical decodedRecoveryInputEncoding (by
    intro input witnesses
    change constructor 0 (recoveryEncoding.encode input ++ (recoveryVerticesEncoding.encode witnesses ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private noncomputable def overrideOPDCRecovery_tm_certificate :
    @Certificate RecoveryInput (fun _ => Option Answer) recoveryEncoding
      (fun _ => recoveryOverrideEncoding) recoveryOverride :=
  (funext overrideWithVertices_eq) ▸ (decodedRecoveryFrame.adapt overrideOPDCRecoveryFromVertices_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity recoveryEncoding) recoveryVerticesCertificate)

private noncomputable def queryOPDCRecovery_tm_certificate :
    @Certificate RecoveryInput (fun _ => FrontierInput) recoveryEncoding
      (fun _ => recoveryFrontierInputEncoding) recoveryQuery :=
  (funext queryWithVertex_eq) ▸ (decodedRecoveryFrame.adapt queryOPDCRecoveryFromVertex_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity recoveryEncoding) recoveryVerticesCertificate)

noncomputable def recoverOPDCAnswer_tm_certificate :
    @Certificate RecoveryInput (fun _ => Answer) recoveryEncoding (fun _ => Answer.binaryEncoding) recover := by
  let finishFrame : PairInput Instance.binaryEncoding frontierResultEncoding :=
    PairInput.ofCanonical recoveryStageEncoding (by
      intro x r
      change constructor 0 (Instance.binaryEncoding.encode x ++ (frontierResultEncoding.encode r ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let choiceFrame : PairInput recoveryOverrideEncoding Answer.binaryEncoding :=
    PairInput.ofCanonical recoveryChoiceEncoding (by
      intro override answer
      change constructor 0 (recoveryOverrideEncoding.encode override ++ (Answer.binaryEncoding.encode answer ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let step := evaluateOPDCFrontier_tm_certificate.comp queryOPDCRecovery_tm_certificate
  let answer := (finishFrame.adapt finishOPDCRecovery_tm_certificate).comp
    (PairCertificate.pair recoverOPDCInstance_tm_certificate step)
  have impl : @Certificate RecoveryInput (fun _ => Answer) recoveryEncoding (fun _ => Answer.binaryEncoding) recoverSplit :=
    (choiceFrame.adapt chooseOPDCAnswer_tm_certificate).comp
      (PairCertificate.pair overrideOPDCRecovery_tm_certificate answer)
  exact recoverSplit_eq ▸ impl

def recoveryFrame : PairInput Instance.binaryEncoding UniqueForwardEOPL.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (UniqueForwardEOPL.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

end TFNP.OPDC.SliceWalk
