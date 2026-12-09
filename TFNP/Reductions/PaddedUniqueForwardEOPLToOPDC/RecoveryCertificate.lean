import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.RecoveryPrograms

/-! # Compose the certified bisection passes for answer recovery -/

namespace TFNP.PaddedLineBisection

open PTime PTime.Encoding PTime.TM
open PaddedUniqueForwardEOPL (Instance Answer)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private noncomputable def inspectCertificate :
    @Certificate LeafInput (fun _ => InspectedPath) leafInputEncoding (fun _ => InspectedPath.binaryEncoding)
      (fun input => inspectPath input.1 input.2.1 input.2.2) := by
  let targetFrame : PairInput vertexEncoding leafInputEncoding :=
    PairInput.ofCanonical targetSeedEncoding (by
      intro leaf input
      change constructor 0 (vertexEncoding.encode leaf ++ (leafInputEncoding.encode input ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let restFrame : PairInput vertexEncoding targetListEncoding :=
    PairInput.ofCanonical inspectionRestEncoding (by
      intro leaf targets
      change constructor 0 (vertexEncoding.encode leaf ++ (targetListEncoding.encode targets ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let preparedFrame : PairInput targetInputEncoding vertexEncoding :=
    PairInput.ofCanonical preparedInspectionEncoding (by
      intro data leaf
      change constructor 0 (targetInputEncoding.encode data ++ (vertexEncoding.encode leaf ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let outputFrame : PairInput targetInputEncoding inspectionRestEncoding :=
    PairInput.ofCanonical inspectionOutputEncoding (by
      intro stem rest
      change constructor 0 (targetInputEncoding.encode stem ++ (inspectionRestEncoding.encode rest ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let seed := (targetFrame.adapt (Certificate.identity targetSeedEncoding)).comp
    (PairCertificate.pair runLeaf_tm_certificate (Certificate.identity leafInputEncoding))
  let prepared := (preparedFrame.adapt (Certificate.identity preparedInspectionEncoding)).comp
    (PairCertificate.pair bisectionPrepareTargets_tm_certificate readTargetLeaf_tm_certificate)
  let data := readInspectionData_tm_certificate
  let leaf := readInspectionLeaf_tm_certificate
  let rest := (restFrame.adapt (Certificate.identity inspectionRestEncoding)).comp
    (PairCertificate.pair leaf (runTargets_tm_certificate.comp data))
  let output := (outputFrame.adapt writeBisectionInspection_tm_certificate).comp (PairCertificate.pair data rest)
  exact output.comp (prepared.comp seed)

private theorem recoveryAssembly :
    (fun (input : RecoveryInput) => finishChoice (prepareChoice input,
      inspectPath (prepareLeft input).1 (prepareLeft input).2.1 (prepareLeft input).2.2,
      inspectPath (prepareRight input).1 (prepareRight input).2.1 (prepareRight input).2.2)) = recoverProjected := by
  funext input
  rcases input with ⟨x, answer⟩
  by_cases valid : x.valid = true
  · cases answer <;> simp [prepareChoice, prepareLeft, prepareRight, leftBlocks, rightBlocks, finishChoice, recoverProjected,
      recoverProjectedPair, valid]
  · simp [prepareChoice, finishChoice, recoverProjected, valid]

noncomputable def recoverProjectedCertificate :
    @Certificate RecoveryInput (fun _ => Answer) recoveryEncoding (fun _ => Answer.binaryEncoding) recoverProjected := by
  let witnessFrame : PairInput InspectedPath.binaryEncoding InspectedPath.binaryEncoding :=
    PairInput.ofCanonical recoveryWitnessesEncoding (by
      intro a b
      change constructor 0 (InspectedPath.binaryEncoding.encode a ++ (InspectedPath.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let outputFrame : PairInput recoveryChoiceEncoding recoveryWitnessesEncoding :=
    PairInput.ofCanonical recoveryOutputEncoding (by
      intro choice witnesses
      change constructor 0 (recoveryChoiceEncoding.encode choice ++ (recoveryWitnessesEncoding.encode witnesses ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let witnesses := (witnessFrame.adapt (Certificate.identity recoveryWitnessesEncoding)).comp
    (PairCertificate.pair (inspectCertificate.comp prepareLeftBisection_tm_certificate)
      (inspectCertificate.comp prepareRightBisection_tm_certificate))
  let output := (outputFrame.adapt finishBisectionChoice_tm_certificate).comp
    (PairCertificate.pair prepareBisectionChoice_tm_certificate witnesses)
  exact recoveryAssembly ▸ output

def recoveryFrame : PairInput Instance.binaryEncoding OPDC.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x answer
    change constructor 0 (Instance.binaryEncoding.encode x ++ (OPDC.Answer.binaryEncoding.encode answer ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

end TFNP.PaddedLineBisection
