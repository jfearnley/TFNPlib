import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.CircuitCertificates

/-! # Constructing the active, potential, and successor circuits -/

namespace TFNP.ForwardLinePadding

open PTime PTime.Encoding PTime.TM ProgramCircuit
open UniqueForwardEOPL (Instance)
open LocalOpt (unsigned)

private def ports (mode : Mode) : Ports :=
  pairPorts (modeEncoding.encode mode, circuitInputs mode, circuitOutputs mode)

private noncomputable def buildCircuit (mode : Mode) : BooleanCircuit := specialize rawCertificate (ports mode)

private theorem circuit_correct (mode : Mode) (v : Bits) (width : v.length = (circuitInputs mode).length) :
    (buildCircuit mode).valid = true ∧ (buildCircuit mode).inputWidth = (circuitInputs mode).length ∧
      (buildCircuit mode).outputWidth = (circuitOutputs mode).length ∧
      (buildCircuit mode).eval v = circuitProgram (mode, v) := by
  have stream : circuitProgramInputEncoding.encode (mode, v) = (ports mode).header ++ encodeList encodeBool v := by
    change constructor 0 (modeEncoding.encode mode ++ (vertexEncoding.encode v ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct rawCertificate (ports mode) mode v width (circuitProgram_length mode v width) stream

noncomputable def buildInstance (x : Instance) : PaddedUniqueForwardEOPL.Instance :=
  attach (buildCircuit (stepMode x), buildCircuit (valueMode x), buildCircuit (activityMode x))

private theorem successorEval (x : Instance) (v : Bits) (width : v.length = (vertexAxes x).length) :
    (buildInstance x).successor.eval v = wireNext x v :=
  (circuit_correct (stepMode x) v width).2.2.2

private theorem valueEval (x : Instance) (v : Bits) (width : v.length = (vertexAxes x).length) :
    (buildInstance x).value v = unsigned (wireValue x v) :=
  congrArg unsigned (circuit_correct (valueMode x) v width).2.2.2

private theorem activityEval (x : Instance) (v : Bits) (width : v.length = (vertexAxes x).length) :
    (buildInstance x).active v = wireActive x v :=
  congrArg (fun bits : Bits => bits.headD false) (circuit_correct (activityMode x) v width).2.2.2

private theorem inputWidth (x : Instance) : (buildInstance x).successor.inputWidth = (vertexAxes x).length :=
  (circuit_correct (stepMode x) ((vertexAxes x).map fun _ => false) (List.length_map _)).2.1

private theorem lastValue_correct (x : Instance) : (buildInstance x).lastValue = lastValue x := by
  have width : (buildInstance x).potential.outputWidth = (potentialAxes x).length :=
    (circuit_correct (valueMode x) ((vertexAxes x).map fun _ => false) (List.length_map _)).2.2.1
  rw [PaddedUniqueForwardEOPL.Instance.lastValue_eq, width, potentialAxes_length, lastValue_eq]

private theorem valid_of_valid (x : Instance) (valid : x.valid = true) : (buildInstance x).valid = true := by
  let z := (vertexAxes x).map fun _ => false
  have fits : z.length = (vertexAxes x).length := List.length_map _
  obtain ⟨sv, si, so, _⟩ := circuit_correct (stepMode x) z fits
  obtain ⟨pv, pi, _, _⟩ := circuit_correct (valueMode x) z fits
  obtain ⟨av, ai, ao, _⟩ := circuit_correct (activityMode x) z fits
  have start : (buildInstance x).successor.zero = z := by
    simp only [BooleanCircuit.zero, List.map_const', z]
    change List.replicate (buildInstance x).successor.inputWidth false = _
    rw [inputWidth]
  have live : (buildInstance x).active z = true := (activityEval x z fits).trans (wireActive_start valid)
  have value : (buildInstance x).value z = 0 := (valueEval x z fits).trans (wireValue_start valid)
  simp only [PaddedUniqueForwardEOPL.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true,
    beq_iff_eq, start]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨sv, si.trans so.symm⟩, pv⟩, av⟩, pi.trans si.symm⟩, ai.trans si.symm⟩, ao⟩, live⟩, value⟩

theorem correct (x : Instance) (answer : PaddedUniqueForwardEOPL.Answer)
    (solution : PaddedUniqueForwardEOPL.IsSolution (buildInstance x) answer) :
    UniqueForwardEOPL.IsSolution true x (recover (x, answer)) :=
  recover_correct_of_evaluation x _ (valid_of_valid x) (inputWidth x) (successorEval x)
    (valueEval x) (activityEval x) (lastValue_correct x) answer solution

ptime_encoding circuitPairEncoding : BooleanCircuit × BooleanCircuit
ptime_encoding circuitTripleEncoding : CircuitTriple
ptime_compile_compact [
  attach as attachPaddedCircuits,
  stepMode as paddedStepMode,
  valueMode as paddedValueMode,
  activityMode as paddedActivityMode
]

noncomputable def buildInstanceCertificate :
    @Certificate Instance (fun _ => PaddedUniqueForwardEOPL.Instance) Instance.binaryEncoding
      (fun _ => PaddedUniqueForwardEOPL.Instance.binaryEncoding) buildInstance := by
  let circuit := (specializeCertificate rawCertificate).comp
    (pairPortsCertificate modeEncoding circuitInputs circuitOutputs paddedCircuitInputs_tm_certificate paddedCircuitOutputs_tm_certificate)
  let pair : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical circuitPairEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++ (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let triple : PairInput BooleanCircuit.binaryEncoding circuitPairEncoding :=
    PairInput.ofCanonical circuitTripleEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++ (circuitPairEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let pairCert := (pair.adapt (Certificate.identity circuitPairEncoding)).comp
    (PairCertificate.pair (circuit.comp paddedValueMode_tm_certificate) (circuit.comp paddedActivityMode_tm_certificate))
  exact (triple.adapt attachPaddedCircuits_tm_certificate).comp
    (PairCertificate.pair (circuit.comp paddedStepMode_tm_certificate) pairCert)

end TFNP.ForwardLinePadding
