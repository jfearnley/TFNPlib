import TFNP.Reductions.EndOfLineToStrongSperner.LabelCircuitSynthesis
import TFNP.Reductions.EndOfLineToStrongSperner.LabelCircuitProgram

/-! # Build the labeled unary grid in polynomial time -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

private noncomputable def foldedLabelAxesCertificate :
    @Certificate EndOfLine.Instance (fun _ => List Unit) EndOfLine.Instance.binaryEncoding
      (fun _ => CircuitClock.axisEncoding) foldedLabelAxes := by
  let frame : PairInput EndOfLine.Instance.binaryEncoding foldCoordinatesEncoding :=
    PairInput.ofCanonical foldedCoordinateInputEncoding (by
      intro x coords
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++ (foldCoordinatesEncoding.encode coords ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let source := Certificate.identity EndOfLine.Instance.binaryEncoding
  let empty := LinearFixpoint.constantCertificate EndOfLine.Instance.binaryEncoding foldCoordinatesEncoding ([] : List Nat)
  let width := (frame.adapt refinementWidth_tm_certificate).comp (PairCertificate.pair source empty)
  exact labelAxesOfSchedule_tm_certificate.comp (axisFoldSchedule_tm_certificate.comp width)

private noncomputable def labelSourceCertificate :
    @Certificate EndOfLine.Instance (fun _ => LabelSourceData) EndOfLine.Instance.binaryEncoding
      (fun _ => labelSourceDataEncoding) (fun x => (EndOfLine.Instance.binaryEncoding.encode x,foldedLabelAxes x)) := by
  let literal := BooleanCircuit.encodeAsBitListCertificate
    EndOfLine.Instance.binaryEncoding labelSignsEncoding labelSignsEncoding_encode
  let frame : PairInput labelSignsEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical labelSourceDataEncoding (by
      intro encoded axes
      change constructor 0 (labelSignsEncoding.encode encoded ++ (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt (Certificate.identity labelSourceDataEncoding)).comp
    (PairCertificate.pair literal foldedLabelAxesCertificate)

private noncomputable def labelDataCertificate :
    @Certificate EndOfLine.Instance (fun _ => LabelCircuitData) EndOfLine.Instance.binaryEncoding
      (fun _ => labelCircuitDataEncoding) labelCircuitData := by
  let fixed := LinearFixpoint.constantCertificate EndOfLine.Instance.binaryEncoding labelCircuitDataEncoding
    labelStatic
  let frame : PairInput labelCircuitDataEncoding labelSourceDataEncoding :=
    PairInput.ofCanonical labelCircuitSourceFrameEncoding (by
      intro machine source
      change constructor 0 (labelCircuitDataEncoding.encode machine ++ (labelSourceDataEncoding.encode source ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt completeLabelCircuitData_tm_certificate).comp (PairCertificate.pair fixed labelSourceCertificate)

set_option maxHeartbeats 1600000 in
noncomputable def synthesizedLabelCertificate :
    @Certificate EndOfLine.Instance (fun _ => StrongSperner.Instance) EndOfLine.Instance.binaryEncoding
      (fun _ => StrongSperner.Instance.binaryEncoding) synthesizedLabel := by
  let clock : @Certificate LabelCircuitData (fun _ => List Unit) labelCircuitDataEncoding
      (fun _ => CircuitClock.axisEncoding) (fun data => CircuitClock.ticks labelTime data.encodedAxes) :=
    (CircuitClock.ticksCertificate labelTime).comp labelClockAxes_tm_certificate
  let frame : PairInput labelCircuitDataEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical labelClockFrameEncoding (by
      intro data ticks
      change constructor 0 (labelCircuitDataEncoding.encode data ++ (CircuitClock.axisEncoding.encode ticks ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact ((frame.adapt buildLabelCircuit_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity labelCircuitDataEncoding) clock)).comp labelDataCertificate

end TFNP.PlanarPath
