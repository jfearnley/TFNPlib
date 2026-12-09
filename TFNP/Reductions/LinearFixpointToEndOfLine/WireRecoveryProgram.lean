import TFNP.Reductions.LinearFixpointToEndOfLine.WireRecovery
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.LinearEvaluation
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledGridColor
import TFNP.Reductions.LinearFixpointToEndOfLine.DenseRecoveryParams
import TFNP.Reductions.LinearFixpointToEndOfLine.IntegerRecoveryProgram

/-! # A certified recovery program from an EndOfLine answer -/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem Kuhn PTime PTime.Encoding PTime.TM

abbrev WireRecoveryInput := Instance × EndOfLine.Answer

structure WireRecoveryPrepared where
  inputValid : Bool
  circuit : Circuit
  sample : List Rational
  mesh : Nat
  deriving BinaryEncoding

def wireAnswerBits (answer : EndOfLine.Answer) : Bits :=
  match answer with
  | .invalidInstance => []
  | .vertex wires => wires

def prepareWireRecovery (input : WireRecoveryInput) : WireRecoveryPrepared :=
  let (x,answer) := input
  let c := x.circuit
  let mesh := powerFor (2,meshTicks c)
  let key := unpackKey (c.inputs,gridTicks c,wireAnswerBits answer)
  let weights := if c.inputs.isEmpty then [] else keyVertexWeights (key.origin,key.order,0)
  ⟨x.valid,c,clippedGridSample (mesh,weights),mesh⟩

def recoveryTraceInput (saved : WireRecoveryPrepared) : LinearEvaluationInput :=
  (saved.circuit,saved.sample,saved.mesh)

def recoveryRegionInput (input : WireRecoveryPrepared × List Rational) : IntegerRecoveryInput :=
  let (saved,traceValues) := input
  let rows := computeDenseConstraints (saved.circuit,traceValues)
  denseRecoveryWithTicks (rows,saved.sample ++ traceValues,circuitFieldTicks saved.circuit)

def finishWireRecovery (input : WireRecoveryPrepared × List Rational) : Answer :=
  let (saved,result) := input
  if saved.inputValid then
    .fixedPoint (result.take saved.circuit.inputs.length) (result.drop saved.circuit.inputs.length)
  else .invalidInstance

def wireRecoveryProgram (input : WireRecoveryInput) : Answer :=
  let saved := prepareWireRecovery input
  let traceValues := evaluateLinearAtScale (recoveryTraceInput saved)
  finishWireRecovery (saved,integerRecoveryProgram (recoveryRegionInput (saved,traceValues)))

private theorem prepareWireRecovery_mesh (x : Instance) (a : EndOfLine.Answer) :
    (prepareWireRecovery (x,a)).mesh = gridMesh x.circuit := by
  simp only [prepareWireRecovery,powerFor_eq,meshTicks_length,gridMesh]

theorem prepareWireRecovery_sample (x : Instance) (a : EndOfLine.Answer) :
    (prepareWireRecovery (x,a)).sample =
      if x.circuit.inputs.isEmpty then [] else wireSample x.circuit (wireAnswerBits a) := by
  unfold prepareWireRecovery
  dsimp only
  rw [powerFor_eq,meshTicks_length,unpackKey_eq,gridTicks_length]
  cases x.circuit.inputs.isEmpty <;> rfl

private theorem prepareWireRecovery_unit (x : Instance) (a : EndOfLine.Answer) :
    (prepareWireRecovery (x,a)).sample.all inUnit = true := by
  unfold prepareWireRecovery
  dsimp only
  exact clippedGridSample_unit _ (by rw [powerFor_eq]; exact Nat.two_pow_pos _) _

private theorem prepareWireRecovery_dvd (x : Instance) (a : EndOfLine.Answer) (q : Rational)
    (present : q ∈ (prepareWireRecovery (x,a)).sample) :
    q.denominator ∣ (prepareWireRecovery (x,a)).mesh := by
  exact clippedGridSample_dvd _ _ q present

theorem wireRecoveryProgram_invalid (x : Instance) (invalid : x.valid = false) (a : EndOfLine.Answer) :
    wireRecoveryProgram (x,a) = .invalidInstance := by
  unfold wireRecoveryProgram finishWireRecovery
  dsimp only
  rw [show (prepareWireRecovery (x,a)).inputValid = x.valid from rfl,invalid]
  rfl

theorem wireRecoveryProgram_eq (x : Instance) (valid : x.valid = true) (a : EndOfLine.Answer)
    (width : (prepareWireRecovery (x,a)).sample.length = x.circuit.inputs.length) :
    wireRecoveryProgram (x,a) = recoverWireAnswer x (wireAnswerBits a) := by
  let saved := prepareWireRecovery (x,a)
  let point := saved.sample
  have syntaxOK := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, Circuit.checkWeights] at syntaxOK
  have cValid : x.circuit.valid = true := syntaxOK.1.1.1.1
  have linear := linearBlock_of_check _ syntaxOK.2
  have positive : 0 < saved.mesh := by rw [prepareWireRecovery_mesh]; exact gridMesh_positive _
  have traceEq : evaluateLinearAtScale (recoveryTraceInput saved) = x.circuit.evaluate point :=
    evaluateLinearAtScale_eq x.circuit cValid linear point width (prepareWireRecovery_unit x a)
      saved.mesh positive (prepareWireRecovery_dvd x a)
  have region : recoveryRegionInput (saved,x.circuit.evaluate point) =
      denseRecoveryInput (computeDenseConstraints (x.circuit,x.circuit.evaluate point))
        (point ++ x.circuit.evaluate point) (CircuitRegionBounds.fieldWidth x.circuit) := by
    unfold recoveryRegionInput
    dsimp only
    rw [denseRecoveryWithTicks_eq,circuitFieldTicks_length]
    rfl
  change finishWireRecovery (saved,integerRecoveryProgram (recoveryRegionInput
    (saved,evaluateLinearAtScale (recoveryTraceInput saved)))) = _
  rw [traceEq,region,integerRecoveryProgram_eq]
  have keep : saved.inputValid = true := valid
  simp only [finishWireRecovery,keep,↓reduceIte]
  change recoverCircuitAnswer x.circuit point = recoverWireAnswer x (wireAnswerBits a)
  unfold recoverWireAnswer
  simp only [valid,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  have shape : x.circuit.inputs.isEmpty = true ↔ ¬ 0 < x.circuit.inputs.length := by
    rw [List.isEmpty_iff_length_eq_zero]
    omega
  have pEq : point = if x.circuit.inputs.isEmpty then [] else wireSample x.circuit (wireAnswerBits a) :=
    prepareWireRecovery_sample x a
  by_cases positiveDim : 0 < x.circuit.inputs.length
  · rw [pEq,ite_eq_right (fun h => (shape.mp h) positiveDim),ite_eq_left positiveDim]
  · rw [pEq,ite_eq_left (shape.mpr positiveDim),ite_eq_right positiveDim]

ptime_compile_compact [
  prepareWireRecovery,
  recoveryTraceInput,
  recoveryRegionInput,
  finishWireRecovery
]

ptime_encoding wireRecoveryInputEncoding : WireRecoveryInput
ptime_encoding wireRecoveryPreparedEncoding : WireRecoveryPrepared
ptime_encoding wireRecoveryStepEncoding : WireRecoveryPrepared × List Rational

private def wireRecoveryStepFrame : PairInput wireRecoveryPreparedEncoding linearTraceOutputEncoding :=
  PairInput.ofCanonical wireRecoveryStepEncoding (by
    intro saved values
    change constructor 0 (wireRecoveryPreparedEncoding.encode saved ++
      (linearTraceOutputEncoding.encode values ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

set_option maxHeartbeats 2500000 in
noncomputable def wireRecoveryProgramCertificate :
    @Certificate WireRecoveryInput (fun _ => Answer) wireRecoveryInputEncoding
      (fun _ => Answer.binaryEncoding) wireRecoveryProgram := by
  let keep := Certificate.identity wireRecoveryPreparedEncoding
  let traceValues := evaluateLinearAtScaleCertificate.comp recoveryTraceInput_tm_certificate
  let region := (wireRecoveryStepFrame.adapt recoveryRegionInput_tm_certificate).comp
    (PairCertificate.pair keep traceValues)
  let solved := integerRecoveryProgramCertificate.comp region
  let finish := (wireRecoveryStepFrame.adapt finishWireRecovery_tm_certificate).comp
    (PairCertificate.pair keep solved)
  exact finish.comp prepareWireRecovery_tm_certificate

end TFNP.LinearFixpoint
