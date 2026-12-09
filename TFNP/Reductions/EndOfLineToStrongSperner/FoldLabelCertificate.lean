import TFNP.Reductions.EndOfLineToStrongSperner.FoldLabelStages
import TFNP.Reductions.EndOfLineToStrongSperner.FoldReplayCapacity

/-! # Polynomial-time evaluation of the padded StrongSperner labels -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

ptime_compile_compact replayFoldMarks as replayFoldMarks

private noncomputable def prepareFoldLabelCertificate :
    @Certificate FoldedPointInput (fun _ => FoldLabelData) foldedCoordinateInputEncoding
      (fun _ => FoldLabelData.binaryEncoding)
      (fun input => prepareLabelData (input,axisFoldSchedule (refinementWidth input))) := by
  let frame : PairInput foldedCoordinateInputEncoding foldScheduleEncoding :=
    PairInput.ofCanonical labelDataFrameEncoding (by
      intro input schedule
      change constructor 0 (foldedCoordinateInputEncoding.encode input ++ (foldScheduleEncoding.encode schedule ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let schedule := axisFoldSchedule_tm_certificate.comp refinementWidth_tm_certificate
  exact (frame.adapt prepareLabelData_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity foldedCoordinateInputEncoding) schedule)

private noncomputable def readLabelScansCertificate :
    @Certificate FoldLabelData (fun _ => FoldLabelScans) FoldLabelData.binaryEncoding
      (fun _ => FoldLabelScans.binaryEncoding) readLabelScans := by
  let scans : PairInput foldMarksEncoding foldMarksEncoding :=
    PairInput.ofCanonical pairedFoldMarksEncoding (by
      intro x y
      change constructor 0 (foldMarksEncoding.encode x ++ (foldMarksEncoding.encode y ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let result := (scans.adapt (Certificate.identity pairedFoldMarksEncoding)).comp
    (PairCertificate.pair (markAxisCertificate.comp labelXScan_tm_certificate)
      (markAxisCertificate.comp labelYScan_tm_certificate))
  let frame : PairInput FoldLabelData.binaryEncoding pairedFoldMarksEncoding :=
    PairInput.ofCanonical labelScanFrameEncoding (by
      intro input read
      change constructor 0 (FoldLabelData.binaryEncoding.encode input ++ (pairedFoldMarksEncoding.encode read ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt saveLabelScans_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity FoldLabelData.binaryEncoding) result)

private noncomputable def replayLabelScansCertificate :
    @Certificate FoldLabelScans (fun _ => Bits) FoldLabelScans.binaryEncoding
      (fun _ => labelSignsEncoding) replayLabelScans := by
  let frame : PairInput FoldLabelScans.binaryEncoding labelSignsEncoding :=
    PairInput.ofCanonical labelReplayFrameEncoding (by
      intro scanned signs
      change constructor 0 (FoldLabelScans.binaryEncoding.encode scanned ++ (labelSignsEncoding.encode signs ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let source := Certificate.identity FoldLabelScans.binaryEncoding
  let initial := refinedSignPairCertificate.comp askBaseSigns_tm_certificate
  let replayX := replayFoldMarks_tm_certificate.comp (frame.adapt startLabelX_tm_certificate)
  let replayY := replayFoldMarks_tm_certificate.comp (frame.adapt startLabelY_tm_certificate)
  exact replayY.comp (PairCertificate.pair source (replayX.comp (PairCertificate.pair source initial)))

noncomputable def compactFoldedPathLabelCertificate :
    @Certificate FoldedPointInput (fun _ => Bits) foldedCoordinateInputEncoding
      (fun _ => labelSignsEncoding) compactFoldedPathLabel := by
  let stages := replayLabelScansCertificate.comp (readLabelScansCertificate.comp prepareFoldLabelCertificate)
  exact retypeCertificate stages id compactFoldedPathLabel (fun _ => rfl)
    fun p => congrArg labelSignsEncoding.encode (compactFoldedPathLabel_staged p)

end TFNP.PlanarPath
