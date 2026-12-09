import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.Correctness

/-! # Synthesizing the three circuits of the pebbling reduction -/

namespace TFNP.ForwardLinePebbling

open PTime PTime.Encoding PTime.TM ProgramCircuit UniqueForwardEOPL

private abbrev Mode := Instance × Option Bool

private def wireProgram (input : Mode × Bits) : Bits :=
  match input.1.2 with
  | none => wireRank (input.1.1, input.2)
  | some backwards => wireStep (input.1.1, backwards, input.2)

private def inputAxes (mode : Mode) : List Unit := vertexAxes mode.1

private def outputAxes (mode : Mode) : List Unit :=
  if mode.2.isNone then timeAxes mode.1 else vertexAxes mode.1

private theorem wireProgram_length (mode : Mode) (bits : Bits) (width : bits.length = (inputAxes mode).length) :
    (wireProgram (mode, bits)).length = (outputAxes mode).length := by
  rcases mode with ⟨x, mode⟩
  cases mode with
  | none => exact wireRank_length x bits
  | some backwards => exact wireStep_length x backwards bits width

section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
ptime_encoding modeEncoding : Mode
ptime_encoding wireProgramInputEncoding : Mode × Bits
ptime_compile wireProgram
ptime_compile inputAxes
ptime_compile outputAxes
end

private noncomputable def rawCertificate :
    @Certificate (Mode × Bits) (fun _ => Bits) wireProgramInputEncoding (fun _ => Raw.encoding) wireProgram :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp wireProgram_tm_certificate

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

private def makeLine (pair : BooleanCircuit × BooleanCircuit) : EndOfLine.Instance := ⟨pair.1, pair.2⟩
private def attachPotential (pair : EndOfLine.Instance × BooleanCircuit) : EndOfPotentialLine.Instance := ⟨pair.1, pair.2⟩
private def successorMode (x : Instance) : Mode := (x, some false)
private def predecessorMode (x : Instance) : Mode := (x, some true)
private def potentialMode (x : Instance) : Mode := (x, none)

noncomputable def buildInstance (x : Instance) : EndOfPotentialLine.Instance :=
  attachPotential (makeLine (buildCircuit (successorMode x), buildCircuit (predecessorMode x)),
    buildCircuit (potentialMode x))

private theorem successorEval (x : Instance) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (buildInstance x).line.successor.eval bits = wireStep (x, false, bits) :=
  (buildCircuit_correct (successorMode x) bits width).2.2.2

private theorem predecessorEval (x : Instance) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (buildInstance x).line.predecessor.eval bits = wireStep (x, true, bits) :=
  (buildCircuit_correct (predecessorMode x) bits width).2.2.2

private theorem potentialEval (x : Instance) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (buildInstance x).value bits = LocalOpt.unsigned (wireRank (x, bits)) := by
  have eq := (buildCircuit_correct (potentialMode x) bits width).2.2.2
  change LocalOpt.unsigned ((buildCircuit (potentialMode x)).eval bits) = _
  rw [eq]
  rfl

private theorem successorWidth (x : Instance) : (buildInstance x).line.successor.inputWidth = (vertexAxes x).length :=
  (buildCircuit_correct (successorMode x) (zeroWires x) (List.length_map _)).2.1

private theorem zero_eq (x : Instance) : (buildInstance x).line.zero = zeroWires x := by
  have width := successorWidth x
  simp only [EndOfLine.Instance.zero, BooleanCircuit.zero, zeroWires, List.map_const']
  change List.replicate (buildInstance x).line.successor.inputWidth false = _
  rw [width]

private theorem valid_of_valid (x : Instance) (valid : x.valid = true) : (buildInstance x).valid = true := by
  let z := zeroWires x
  have fits : z.length = (vertexAxes x).length := List.length_map _
  obtain ⟨sv, si, so, _⟩ := buildCircuit_correct (successorMode x) z fits
  obtain ⟨pv, pi, po, _⟩ := buildCircuit_correct (predecessorMode x) z fits
  obtain ⟨vv, vi, _, _⟩ := buildCircuit_correct (potentialMode x) z fits
  have zero := zero_eq x
  have zeroFits : (Vertex.source).Fits x := trivial
  have stays : wireStep (x, true, z) = z := wireStep_encode x valid true zeroFits
  have moves : wireStep (x, false, z) ≠ z := by
    have step := wireStep_encode x valid false zeroFits
    change wireStep (x, false, z) = encodeVertex x (.atTime (initial x)) at step
    intro stuck
    rw [stuck] at step
    have head := congrArg (fun bits : Bits => bits.headD false) step
    simp [z, zeroWires, vertexAxes, encodeVertex] at head
  have valueZero : LocalOpt.unsigned (wireRank (x, z)) = 0 := by
    have source : decodeVertex x z = .source := decode_encode x zeroFits
    have checked (c : Configuration) (h : decodeVertex x z = .atTime c) : c.check x = true := by
      rw [source] at h
      contradiction
    simpa only [source, Vertex.potential] using wireRank_value x checked
  have line : (buildInstance x).line.valid = true := by
    simp only [EndOfLine.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne, zero]
    refine ⟨⟨⟨⟨⟨sv, si.trans so.symm⟩, pv, pi.trans po.symm⟩, si.trans pi.symm⟩, ?_⟩, ?_⟩
    · rw [predecessorEval x z fits]
      exact stays
    · rw [successorEval x z fits]
      exact moves
  simp only [EndOfPotentialLine.Instance.valid, Bool.and_eq_true, beq_iff_eq, zero]
  refine ⟨⟨⟨line, vv⟩, vi.trans si.symm⟩, ?_⟩
  rw [potentialEval x z fits]
  exact valueZero

theorem correct (x : Instance) (answer : UniqueEndOfPotentialLine.Answer)
    (solved : UniqueEndOfPotentialLine.IsSolution (buildInstance x) answer) : IsSolution true x (recover (x, answer)) :=
  recover_correct_of_evaluation x (buildInstance x) (successorWidth x) (zero_eq x) (valid_of_valid x)
    (successorEval x) (predecessorEval x) (potentialEval x) answer solved

ptime_encoding circuitPairEncoding : BooleanCircuit × BooleanCircuit
ptime_encoding instancePairEncoding : EndOfLine.Instance × BooleanCircuit
ptime_compile_compact [makeLine, attachPotential, successorMode, predecessorMode, potentialMode]

private noncomputable def buildCircuitCertificate :
    @Certificate Mode (fun _ => BooleanCircuit) modeEncoding (fun _ => BooleanCircuit.binaryEncoding) buildCircuit :=
  (specializeCertificate rawCertificate).comp
    (pairPortsCertificate modeEncoding inputAxes outputAxes inputAxes_tm_certificate outputAxes_tm_certificate)

noncomputable def buildInstanceCertificate :
    @Certificate Instance (fun _ => EndOfPotentialLine.Instance) Instance.binaryEncoding
      (fun _ => EndOfPotentialLine.Instance.binaryEncoding) buildInstance := by
  let lineFrame : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical circuitPairEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++ (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let instanceFrame : PairInput EndOfLine.Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical instancePairEncoding (by
      intro a b
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode a ++ (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let succCert := buildCircuitCertificate.comp successorMode_tm_certificate
  let predCert := buildCircuitCertificate.comp predecessorMode_tm_certificate
  let valCert := buildCircuitCertificate.comp potentialMode_tm_certificate
  let lineCert := (lineFrame.adapt makeLine_tm_certificate).comp (PairCertificate.pair succCert predCert)
  exact (instanceFrame.adapt attachPotential_tm_certificate).comp (PairCertificate.pair lineCert valCert)

end TFNP.ForwardLinePebbling
