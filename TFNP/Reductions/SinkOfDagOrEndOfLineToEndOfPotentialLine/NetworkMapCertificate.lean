import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkCircuitSynthesis
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkCircuitProgram

/-! # Compose certificates for the three circuits of an EOPL instance -/

namespace TFNP.PathCompression

open LinearFixpoint PTime PTime.Encoding PTime.TM

private noncomputable def networkSourceCertificate :
    @Certificate Source (fun _ => GridSourceData) networkSourceEncoding
      (fun _ => gridSourceDataEncoding) networkSourceData := by
  let literal := BooleanCircuit.encodeAsBitListCertificate NetworkData.binaryEncoding gridTransitionOutputEncoding
    gridTransitionOutputEncoding_agrees
  let frame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro source axes
      change constructor 0 (gridTransitionOutputEncoding.encode source ++
        (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair (literal.comp networkData_tm_certificate) networkWireAxes_tm_certificate)

private noncomputable def networkDataCertificate :
    @Certificate Source (fun _ => NetworkCircuitData) networkSourceEncoding
      (fun _ => networkCircuitDataEncoding) networkCircuitData := by
  let constant := constantCertificate networkSourceEncoding gridCircuitDataEncoding networkStatic
  let frame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro fixed source
      change constructor 0 (gridCircuitDataEncoding.encode fixed ++ (gridSourceDataEncoding.encode source ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt completeNetworkData_tm_certificate).comp (PairCertificate.pair constant networkSourceCertificate)

private noncomputable def buildWithOwnClocks (data : NetworkCircuitData) : EndOfPotentialLine.Instance :=
  attachRank (gridCircuitsWithClock (data.1,CircuitClock.ticks networkTime data.1.inputAxes),
    gridCircuitsWithClock (data.2,CircuitClock.ticks networkTime data.2.inputAxes))

private noncomputable def circuitPairCertificate :
    @Certificate NetworkCircuitData (fun _ => EndOfPotentialLine.Instance) networkCircuitDataEncoding
      (fun _ => EndOfPotentialLine.Instance.binaryEncoding) buildWithOwnClocks := by
  let line := (gridClockCertificate networkTime).comp networkLineData_tm_certificate
  let rank := (gridClockCertificate networkTime).comp networkRankData_tm_certificate
  let frame : PairInput EndOfLine.Instance.binaryEncoding EndOfLine.Instance.binaryEncoding :=
    PairInput.ofCanonical networkAttachRankEncoding (by
      intro a b
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode a ++ (EndOfLine.Instance.binaryEncoding.encode b ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt attachRank_tm_certificate).comp (PairCertificate.pair line rank)

noncomputable def synthesizedNetworkCertificate :
    @Certificate Source (fun _ => EndOfPotentialLine.Instance) networkSourceEncoding
      (fun _ => EndOfPotentialLine.Instance.binaryEncoding) synthesizedNetwork := by
  refine retypeCertificate (circuitPairCertificate.comp networkDataCertificate) id synthesizedNetwork
    (fun _ => rfl) (fun x => congrArg EndOfPotentialLine.Instance.binaryEncoding.encode ?_)
  let d := networkCircuitData x
  have same : d.1.inputAxes = d.2.inputAxes := completeNetworkData_sameWidth networkStatic (networkSourceData x)
  change networkCircuitsWithClock (d,CircuitClock.ticks networkTime d.1.inputAxes) = buildWithOwnClocks d
  simp only [networkCircuitsWithClock,networkLineFrame,networkRankFrame,buildWithOwnClocks]
  rw [← same]

end TFNP.PathCompression
