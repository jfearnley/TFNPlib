import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedCircuitProgram

/-! # Synthesize the circuit that labels rounded sign samples -/

namespace TFNP.NDStrongTucker

open PTime PTime.Encoding PTime.TM ProgramCircuit

private noncomputable def rawRoundedLabelCertificate :
    @Certificate (Instance × Bits) (fun _ => Bits) roundedLabelInputEncoding (fun _ => Raw.encoding) roundedLabel :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp consensusRoundedLabel_tm_certificate

attribute [local irreducible] rawRoundedLabelCertificate

private def roundedPorts (x : Instance) : Ports :=
  pairPorts (Tucker.Instance.binaryEncoding.encode x, sampleAxes x, labelAxes x)

noncomputable def roundedCircuit (x : Instance) : BooleanCircuit := specialize rawRoundedLabelCertificate (roundedPorts x)

theorem roundedCircuit_correct {x : Instance} (valid : NDStrongTucker.valid x = true) (p : Bits)
    (width : p.length = (sampleAxes x).length) :
    (roundedCircuit x).valid = true ∧ (roundedCircuit x).inputWidth = (sampleAxes x).length ∧
      (roundedCircuit x).outputWidth = x.bounds.length ∧ (roundedCircuit x).eval p = roundedLabel (x, p) := by
  have stream : roundedLabelInputEncoding.encode (x, p) = (roundedPorts x).header ++ encodeList encodeBool p := by
    change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (vertexEncoding.encode p ++ [])) = _
    simp only [roundedPorts, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  have labelLen : x.labeling.outputWidth = x.bounds.length := by
    have circuit := (Bool.and_eq_true_iff.mp valid).2
    simp only [Tucker.Instance.valid, Bool.and_eq_true, beq_iff_eq] at circuit
    exact circuit.2
  have count : (roundedLabel (x, p)).length = (roundedPorts x).outputs.length := by
    rw [roundedLabel, BooleanCircuit.eval_length, labelLen]
    simp [roundedPorts, pairPorts, labelAxes]
  simpa only [roundedCircuit, roundedPorts, pairPorts, labelAxes, List.length_map] using
    specialize_correct rawRoundedLabelCertificate (roundedPorts x) x p width count stream

noncomputable def roundedCircuitCertificate :
    @Certificate Instance (fun _ => BooleanCircuit) Tucker.Instance.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) roundedCircuit :=
  (specializeCertificate rawRoundedLabelCertificate).comp
    (pairPortsCertificate Tucker.Instance.binaryEncoding sampleAxes labelAxes consensusSampleAxes_tm_certificate consensusLabelAxes_tm_certificate)

end TFNP.NDStrongTucker
