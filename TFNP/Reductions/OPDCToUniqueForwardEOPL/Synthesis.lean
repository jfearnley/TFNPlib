import TFNP.Reductions.OPDCToUniqueForwardEOPL.Recovery
import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireCertificates

/-! # Building the scheduled OPDC forward-line instance -/

namespace TFNP.OPDC.SliceWalk

open PTime PTime.Encoding PTime.TM ProgramCircuit

private def ports (mode : Mode) : Ports :=
  pairPorts (modeEncoding.encode mode, inputAxes mode, outputAxes mode)

private noncomputable def buildCircuit (mode : Mode) : BooleanCircuit := specialize rawCertificate (ports mode)

private theorem buildCircuit_correct (mode : Mode) (bits : Bits) (width : bits.length = (inputAxes mode).length) :
    (buildCircuit mode).valid = true ∧ (buildCircuit mode).inputWidth = (inputAxes mode).length ∧
      (buildCircuit mode).outputWidth = (outputAxes mode).length ∧
      (buildCircuit mode).eval bits = wireProgram (mode, bits) := by
  have stream : wireProgramInputEncoding.encode (mode, bits) = (ports mode).header ++ encodeList encodeBool bits := by
    change constructor 0 (modeEncoding.encode mode ++ (vertexEncoding.encode bits ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct rawCertificate (ports mode) mode bits width (wireProgram_length mode bits width) stream

private def makeLine (pair : BooleanCircuit × BooleanCircuit) : UniqueForwardEOPL.Instance := ⟨pair.1, pair.2⟩
private def successorMode (x : Instance) : Mode := (x, false)
private def potentialMode (x : Instance) : Mode := (x, true)

noncomputable def buildInstance (x : Instance) : UniqueForwardEOPL.Instance :=
  makeLine (buildCircuit (successorMode x), buildCircuit (potentialMode x))

private theorem successorEval (x : Instance) (valid : x.valid = true) (bits : Bits)
    (width : bits.length = (vertexAxes x).length) : (buildInstance x).successor.eval bits = wireNext x bits := by
  have eq := (buildCircuit_correct (successorMode x) bits width).2.2.2
  change (buildCircuit (successorMode x)).eval bits = wireNext x bits
  simpa only [successorMode, wireProgram_successor x bits valid] using eq

private theorem potentialEval (x : Instance) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (buildInstance x).value bits = LocalOpt.unsigned (wirePotential x bits) := by
  have eq := (buildCircuit_correct (potentialMode x) bits width).2.2.2
  change LocalOpt.unsigned ((buildCircuit (potentialMode x)).eval bits) = _
  rw [eq]
  rfl

private theorem successorWidth (x : Instance) : (buildInstance x).successor.inputWidth = (vertexAxes x).length :=
  (buildCircuit_correct (successorMode x) ((vertexAxes x).map fun _ => false) (List.length_map _)).2.1

private theorem valid_of_valid (x : Instance) (valid : x.valid = true) : (buildInstance x).valid = true := by
  let z := encodeVertex x .source
  have zeroFits : (Vertex.source).Fits x := trivial
  have fits : z.length = (vertexAxes x).length := encodeVertex_length valid zeroFits
  obtain ⟨sv, si, so, _⟩ := buildCircuit_correct (successorMode x) z fits
  obtain ⟨pv, pi, _, _⟩ := buildCircuit_correct (potentialMode x) z fits
  have zero : (buildInstance x).successor.zero = z := by
    simp only [BooleanCircuit.zero, List.map_const']
    show List.replicate (buildInstance x).successor.inputWidth false = z
    rw [successorWidth]
    simp [z, encodeVertex, vertexAxes, List.map_const', List.replicate_succ]
  have moves : wireNext x z ≠ z := by
    have step := wireNext_from_vertex valid zeroFits
    change wireNext x z = encodeVertex x (.atFrontier (initial x)) at step
    intro stuck
    rw [stuck] at step
    have head := congrArg (fun bits : Bits => bits.headD false) step
    simp [z, encodeVertex] at head
  have valueZero : LocalOpt.unsigned (wirePotential x z) = 0 := by
    have source : decodeVertex x z = .source := decodeVertex_encode valid zeroFits
    have inputFits : (decodeVertex x z).Fits x := by rw [source]; trivial
    simpa only [source, potential] using wirePotential_value inputFits
  simp only [UniqueForwardEOPL.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, zero]
  refine ⟨⟨⟨⟨⟨sv, si.trans so.symm⟩, pv⟩, pi.trans si.symm⟩, ?_⟩, ?_⟩
  · rw [successorEval x valid z fits]
    exact moves
  · rw [potentialEval x z fits]
    exact valueZero

theorem correct (x : Instance) (answer : UniqueForwardEOPL.Answer)
    (solved : UniqueForwardEOPL.IsSolution false (buildInstance x) answer) : IsSolution x (recover (x, answer)) :=
  recover_correct_of_evaluation x (buildInstance x) (successorWidth x) (valid_of_valid x)
    (successorEval x) (potentialEval x) answer solved

ptime_encoding circuitPairEncoding : BooleanCircuit × BooleanCircuit
ptime_compile_compact [
  makeLine as attachOPDCCircuits,
  successorMode as opdcSuccessorMode,
  potentialMode as opdcPotentialMode
]

noncomputable def buildInstanceCertificate :
    @Certificate Instance (fun _ => UniqueForwardEOPL.Instance) Instance.binaryEncoding
      (fun _ => UniqueForwardEOPL.Instance.binaryEncoding) buildInstance := by
  let frame : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical circuitPairEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++ (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let synthesize := (specializeCertificate rawCertificate).comp
    (pairPortsCertificate modeEncoding inputAxes outputAxes opdcInputAxes_tm_certificate opdcOutputAxes_tm_certificate)
  exact (frame.adapt attachOPDCCircuits_tm_certificate).comp
    (PairCertificate.pair (synthesize.comp opdcSuccessorMode_tm_certificate)
      (synthesize.comp opdcPotentialMode_tm_certificate))

end TFNP.OPDC.SliceWalk
