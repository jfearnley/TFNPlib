import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.ProjectedRecovery
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.DirectionCertificates

/-! # Constructing the OPDC circuit for a padded forward line -/

namespace TFNP.PaddedLineBisection

open PTime PTime.Encoding PTime.TM ProgramCircuit
open PaddedUniqueForwardEOPL (Instance)

private def ports (x : Instance) : Ports :=
  pairPorts (Instance.binaryEncoding.encode x, inputAxes x, outputAxes x)

private noncomputable def cubeCircuit (x : Instance) : BooleanCircuit := specialize rawDirectionCertificate (ports x)

noncomputable def buildCube (x : Instance) : OPDC.Instance := attachCube (x, cubeCircuit x)

private theorem circuit_correct (x : Instance) (p : Bits) (width : p.length = (inputAxes x).length) :
    (cubeCircuit x).valid = true ∧ (cubeCircuit x).inputWidth = (inputAxes x).length ∧
      (cubeCircuit x).outputWidth = (outputAxes x).length ∧ (cubeCircuit x).eval p = directionBits (x, p) := by
  have stream : directionInputEncoding.encode (x, p) = (ports x).header ++ encodeList encodeBool p := by
    change constructor 0 (Instance.binaryEncoding.encode x ++ (vertexEncoding.encode p ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  have agrees : foldDirectionBits (x, p) = directionBits (x, p) := by
    rw [foldDirectionBits_eq, boundedDirectionBits_eq width]
  have outputLength : (foldDirectionBits (x, p)).length = (outputAxes x).length :=
    agrees ▸ directionBits_length width
  simpa only [cubeCircuit, ports, pairPorts, agrees] using
    specialize_correct rawDirectionCertificate (ports x) x p width outputLength stream

private theorem cube_valid (x : Instance) : (buildCube x).valid = true := by
  obtain ⟨valid, inputWidth, outputWidth, _⟩ := circuit_correct x ((inputAxes x).map fun _ => false) (List.length_map _)
  have outputs : (outputAxes x).length = 2 * (inputAxes x).length := by
    simp [outputAxes, List.length_flatMap, List.map_const', List.sum_replicate]
    omega
  have dims : (buildCube x).bounds.length = (inputAxes x).length := List.length_map _
  change (attachCube (x, cubeCircuit x)).valid = true
  simp only [OPDC.Instance.valid, coordinateSlots, Nat.mul_one, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨valid, inputWidth.trans dims.symm⟩, outputWidth.trans (outputs.trans (congrArg (2 * ·) dims.symm))⟩

theorem correct (x : Instance) (answer : OPDC.Answer) (solution : OPDC.IsSolution (buildCube x) answer) :
    PaddedUniqueForwardEOPL.IsSolution x (recoverProjected (x, answer)) := by
  have inputWidth := (circuit_correct x ((inputAxes x).map fun _ => false) (List.length_map _)).2.1
  exact recoverProjected_correct x (cubeCircuit x) (cube_valid x) inputWidth (fun p width => (circuit_correct x p width).2.2.2)
    answer solution

ptime_encoding attachmentEncoding : Instance × BooleanCircuit
ptime_compile_compact attachCube as attachBisectionCube

noncomputable def buildCubeCertificate :
    @Certificate Instance (fun _ => OPDC.Instance) Instance.binaryEncoding
      (fun _ => OPDC.Instance.binaryEncoding) buildCube := by
  let framed : PairInput Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical attachmentEncoding (by
      intro x c
      change constructor 0 (Instance.binaryEncoding.encode x ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let circuit := (specializeCertificate rawDirectionCertificate).comp
    (pairPortsCertificate Instance.binaryEncoding inputAxes outputAxes bisectionInputs_tm_certificate bisectionOutputs_tm_certificate)
  exact (framed.adapt attachBisectionCube_tm_certificate).comp (PairCertificate.pair
    (Certificate.identity Instance.binaryEncoding) circuit)

end TFNP.PaddedLineBisection
