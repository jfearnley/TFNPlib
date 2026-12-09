import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoverySplit
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeSelectionCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ScanCertificate

/-! # The polynomial-time transition on an already decoded frontier -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding PTime.TM

def evaluateCompactFrontier (input : FrontierInput) : CompactResult :=
  advanceCompact input.1 input.1.bounds.length [] input.2

def frontierInstance (input : FrontierInput) : Instance := input.1

def finishCompactFrontier (input : FrontierInput × CompactResult) : SearchResult :=
  restoreUpdate input.1.1 input.1.2 input.2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding frontierResultEncoding : SearchResult
ptime_encoding compactResultEncoding : CompactResult
ptime_encoding compactFrontierFrameEncoding : FrontierInput × CompactResult
ptime_compile frontierInstance
ptime_compile finishCompactFrontier

private noncomputable def evaluateCompactFrontier_tm_certificate :
    @Certificate FrontierInput (fun _ => CompactResult) frontierInputEncoding
      (fun _ => compactResultEncoding) evaluateCompactFrontier := by
  let frame : PairInput Instance.binaryEncoding FrontierScan.binaryEncoding :=
    PairInput.ofCanonical resumeSelectionInputEncoding (by
      intro x scan
      change constructor 0 (Instance.binaryEncoding.encode x ++ (FrontierScan.binaryEncoding.encode scan ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  have same : (fun input => finishFrontierScan input.1 (scanFrontier input)) = evaluateCompactFrontier :=
    funext scanFrontier_eq
  exact same ▸ (frame.adapt finishFrontierScanCertificate).comp
    (PairCertificate.pair frontierInstance_tm_certificate scanOPDCFrontier_tm_certificate)

noncomputable def evaluateOPDCFrontier_tm_certificate :
    @Certificate FrontierInput (fun _ => SearchResult) frontierInputEncoding (fun _ => frontierResultEncoding) evaluateFrontier := by
  let frame : PairInput frontierInputEncoding compactResultEncoding :=
    PairInput.ofCanonical compactFrontierFrameEncoding (by
      intro input result
      change constructor 0 (frontierInputEncoding.encode input ++ (compactResultEncoding.encode result ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt finishCompactFrontier_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity frontierInputEncoding) evaluateCompactFrontier_tm_certificate)

end TFNP.OPDC.SliceWalk
