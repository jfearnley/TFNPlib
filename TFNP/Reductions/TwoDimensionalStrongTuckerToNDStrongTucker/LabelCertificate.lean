import TFNP.Core.Composition
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.LabelEvaluation

/-! # Compose the separate folded-grid labeling programs -/

namespace TFNP.StrongTuckerFolding

open PTime PTime.Encoding PTime.TM

private def pairTraces (input : AxisTraceSeed) : AxisTracePair :=
  (runAxisTrace (horizontalTraceInput input), runAxisTrace (verticalTraceInput input))

private noncomputable def pairTracesCertificate :
    @Certificate AxisTraceSeed (fun _ => AxisTracePair) axisTraceSeedEncoding
      (fun _ => axisTracePairEncoding) pairTraces := by
  let frame : PairInput axisTraceEncoding axisTraceEncoding :=
    PairInput.ofCanonical axisTracePairEncoding (by
      intro x y
      change constructor 0 (axisTraceEncoding.encode x ++ (axisTraceEncoding.encode y ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt (Certificate.identity axisTracePairEncoding)).comp (PairCertificate.pair
    (runFoldedAxisTrace_tm_certificate.comp horizontalTraceInput_tm_certificate)
    (runFoldedAxisTrace_tm_certificate.comp verticalTraceInput_tm_certificate))

private def traceCoordinateInput (input : Tucker.Instance × Bits) : List Unit × AxisTracePair :=
  (traceSlotTicks input, pairTraces (prepareAxisTraces input))

private noncomputable def prepareAxisTraces_tm_certificate :
    @Certificate (Tucker.Instance × Bits) (fun _ => AxisTraceSeed) foldedLabelInputEncoding
      (fun _ => axisTraceSeedEncoding) prepareAxisTraces := by
  let frame : PairInput SquarePlan.binaryEncoding vertexEncoding :=
    PairInput.ofCanonical axisTraceSeedInputEncoding (by
      intro plan bits
      change constructor 0 (SquarePlan.binaryEncoding.encode plan ++ (vertexEncoding.encode bits ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt seedAxisTraces_tm_certificate).comp
    (PairCertificate.pair (foldedTuckerPlan_tm_certificate.comp traceInstance_tm_certificate) traceBits_tm_certificate)

private noncomputable def traceCoordinateFrame : PairInput traceTicksEncoding axisTracePairEncoding :=
  PairInput.ofCanonical traceCoordinateInputEncoding (by
    intro ticks axes
    change constructor 0 (traceTicksEncoding.encode ticks ++ (axisTracePairEncoding.encode axes ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private noncomputable def framedTraceCertificate :
    @Certificate (Tucker.Instance × Bits) (fun _ => List Unit × AxisTracePair) foldedLabelInputEncoding
      (fun _ => pairEncoding traceTicksEncoding axisTracePairEncoding) traceCoordinateInput :=
  PairCertificate.pair traceSlotTicks_tm_certificate (pairTracesCertificate.comp prepareAxisTraces_tm_certificate)

private def labelFromTrace (input : Tucker.Instance × Bits) : Bits :=
  let trace := traceCoordinateInput input
  evaluateLabelTrace (labelTraceCircuit input, traceCoordinates trace, traceAxes trace)

private theorem labelFromTrace_eq : labelFromTrace = labelBits := by
  funext input
  rcases input with ⟨x, bits⟩
  simp only [labelFromTrace, traceCoordinateInput, pairTraces, runAxisTrace_eq, evaluateLabelTrace, replayDecorations_eq]
  rfl

noncomputable def foldedTuckerLabel_tm_certificate :
    @Certificate (Tucker.Instance × Bits) (fun _ => Bits) foldedLabelInputEncoding
      (fun _ => vertexEncoding) labelBits := by
  let fields : PairInput vertexEncoding axisTracePairEncoding :=
    PairInput.ofCanonical tracedLabelEncoding (by
      intro bits axes
      change constructor 0 (vertexEncoding.encode bits ++ (axisTracePairEncoding.encode axes ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let frame : PairInput BooleanCircuit.binaryEncoding fields.encoding :=
    PairInput.ofCanonical labelTraceInputEncoding (by
      intro c trace
      change constructor 0 (BooleanCircuit.binaryEncoding.encode c ++ (fields.encoding.encode trace ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let coordinates := (fields.adapt (Certificate.identity fields.encoding)).comp
    (PairCertificate.pair traceCoordinates_tm_certificate traceAxes_tm_certificate)
  exact labelFromTrace_eq ▸ (frame.adapt evaluateLabelTrace_tm_certificate).comp
    (PairCertificate.pair labelTraceCircuit_tm_certificate ((traceCoordinateFrame.adapt coordinates).comp framedTraceCertificate))

end TFNP.StrongTuckerFolding
