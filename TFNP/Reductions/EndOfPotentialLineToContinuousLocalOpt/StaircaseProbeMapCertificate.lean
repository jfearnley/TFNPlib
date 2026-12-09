import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeSynthesis

/-! # Compose the PTime stages that generate the Boolean stencil circuit -/

namespace TFNP.MeteredSubdivision

open PTime PTime.Encoding PTime.TM LinearFixpoint

attribute [local irreducible] staircaseProbeRawCertificate probeStatic probeTime

private noncomputable def staircaseProbeSourceCertificate :
    @Certificate EndOfPotentialLine.Instance (fun _ => GridSourceData) EndOfPotentialLine.Instance.binaryEncoding
      (fun _ => gridSourceDataEncoding) staircaseProbeSource := by
  let quoted := BooleanCircuit.encodeAsBitListCertificate EndOfPotentialLine.Instance.binaryEncoding
    gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees
  let header : @Certificate EndOfPotentialLine.Instance (fun _ => Bits) EndOfPotentialLine.Instance.binaryEncoding
      (fun _ => gridTransitionOutputEncoding) staircaseProbePrefix := prependStaircaseHeader_tm_certificate.comp quoted
  let frame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro bits axes
      change constructor 0 (gridTransitionOutputEncoding.encode bits ++ (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair header staircaseProbeAxes_tm_certificate)

private noncomputable def staircaseProbeDataCertificate :
    @Certificate EndOfPotentialLine.Instance (fun _ => GridCircuitData) EndOfPotentialLine.Instance.binaryEncoding
      (fun _ => gridCircuitDataEncoding) staircaseProbeData := by
  let fixed : @Certificate EndOfPotentialLine.Instance (fun _ => GridCircuitData)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => gridCircuitDataEncoding) (fun _ => probeStatic) :=
    constantCertificate EndOfPotentialLine.Instance.binaryEncoding gridCircuitDataEncoding probeStatic
  let frame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro static src
      change constructor 0 (gridCircuitDataEncoding.encode static ++ (gridSourceDataEncoding.encode src ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt completeStaircaseProbeData_tm_certificate).comp
    (PairCertificate.pair fixed staircaseProbeSourceCertificate)

noncomputable def staircaseProbeCircuitCertificate :
    @Certificate EndOfPotentialLine.Instance (fun _ => BooleanCircuit) EndOfPotentialLine.Instance.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) staircaseProbeCircuit := by
  let clock : @Certificate GridCircuitData (fun _ => List Unit) gridCircuitDataEncoding
      (fun _ => CircuitClock.axisEncoding) (fun data => CircuitClock.ticks probeTime data.inputAxes) :=
    (CircuitClock.ticksCertificate probeTime).comp circuitClockAxes_tm_certificate
  let frame : PairInput gridCircuitDataEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridClockFrameEncoding (by
      intro data axis
      change constructor 0 (gridCircuitDataEncoding.encode data ++ (CircuitClock.axisEncoding.encode axis ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact ((frame.adapt staircaseProbeWithClock_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity gridCircuitDataEncoding) clock)).comp staircaseProbeDataCertificate

end TFNP.MeteredSubdivision
