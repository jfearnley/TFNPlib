import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeFinishCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeFlagCapacity

/-! # Select a resume by index and construct its full result once -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding PTime.TM

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile readResumeFlags as readOPDCResumeFlags
ptime_compile collectResumeFlags as collectOPDCResumeFlags
ptime_compile selectFromCollectedFlags as indexOPDCResume

private noncomputable def selectOPDCResume_tm_certificate :
    @Certificate (Instance × FrontierScan) (fun _ => Nat) resumeSelectionInputEncoding (fun _ => inferInstance)
      selectScannedResume :=
  (funext selectFromCollectedFlags_eq) ▸ indexOPDCResume_tm_certificate.comp
    (collectOPDCResumeFlags_tm_certificate.comp readOPDCResumeFlags_tm_certificate)

noncomputable def finishFrontierScanCertificate :
    @Certificate (Instance × FrontierScan) (fun _ => CompactResult) resumeSelectionInputEncoding
      (fun _ => resumedCompactEncoding) (fun input => finishFrontierScan input.1 input.2) := by
  let frame : PairInput resumeSelectionInputEncoding (inferInstance : BinaryEncoding Nat) :=
    PairInput.ofCanonical resumeIndexFrameEncoding (by
      intro input index
      change constructor 0 (resumeSelectionInputEncoding.encode input ++ (encodeNat index ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  exact (funext finishScannedResume_eq) ▸ (frame.adapt finishOPDCResume_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity resumeSelectionInputEncoding) selectOPDCResume_tm_certificate)

end TFNP.OPDC.SliceWalk
