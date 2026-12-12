import TFNP.Core.ConstantCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaEvaluationStages
import PTime.TM.Pair

/-! # Compose the five polynomial-time plane builders of a mesa -/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding PTime.TM StaircaseSmoothing

private abbrev EvaluationCertificate (encoding : BinaryEncoding β) (f : MesaEvaluationInput → β) :=
  @Certificate MesaEvaluationInput (fun _ => β) mesaEvaluationInputEncoding (fun _ => encoding) f

attribute [local irreducible] planeBlock finishMesaEvaluation planeBlock_tm_certificate
  planeArguments_tm_certificate appendSector_tm_certificate

set_option maxHeartbeats 2000000 in
private theorem planeArgumentsInput_layout (input : MesaEvaluationInput) (suffix : AssemblyState × Nat) :
    planeArgumentsInputEncoding.encode (input, suffix) = constructor 0
      (mesaEvaluationInputEncoding.encode input ++ (assemblyPlaneIndexEncoding.encode suffix ++ [])) := by
  rcases input with ⟨⟨⟨oracle, base⟩, ⟨a, b, c⟩⟩, wires⟩
  rcases suffix with ⟨⟨gates, next, outputs⟩, field⟩
  rfl

set_option maxHeartbeats 5000000 in
private noncomputable def evaluationPlaneCertificate {state : MesaEvaluationInput → AssemblyState}
    (prev : EvaluationCertificate assemblyStateEncoding state) (field : Nat) :
    EvaluationCertificate assemblyStateEncoding (fun input => evaluationPlane input (state input) field) := by
  let index : EvaluationCertificate natBinaryEncoding (fun _ => field) :=
    LinearFixpoint.constantCertificate mesaEvaluationInputEncoding natBinaryEncoding field
  let partialInput : EvaluationCertificate assemblyPlaneIndexEncoding (fun input => (state input, field)) :=
    prev.pairConstructor index (fun _ _ => rfl)
  let prepare : EvaluationCertificate planeArgumentsInputEncoding
      (fun input => (input, state input, field)) :=
    (Certificate.identity mesaEvaluationInputEncoding).pairConstructor partialInput planeArgumentsInput_layout
  let args : EvaluationCertificate planeBlockInputEncoding
      (planeArguments ∘ fun input => (input, state input, field)) :=
    Certificate.comp planeArguments_tm_certificate prepare
  let makePlane := fun (input : PlaneInput) => planeBlock input.1.1.1 input.1.1.2 input.1.2 input.2
  let fromSource := fun input => planeArguments (input, state input, field)
  let plane : EvaluationCertificate clippedBlockEncoding (makePlane ∘ fromSource) :=
    Certificate.comp (f := fromSource) (g := makePlane) planeBlock_tm_certificate args
  let frame : EvaluationCertificate appendSectorInputEncoding
      (fun input => (state input, makePlane (fromSource input))) :=
    prev.pairConstructor plane (fun _ _ => rfl)
  change EvaluationCertificate assemblyStateEncoding
    (appendSector ∘ fun input => (state input, makePlane (fromSource input)))
  exact Certificate.comp appendSector_tm_certificate frame

attribute [local irreducible] evaluationPlaneCertificate evaluationPlane startMesaEvaluation_tm_certificate
  mesaEvaluationOracle_tm_certificate finishMesaEvaluation_tm_certificate

set_option maxHeartbeats 2000000 in
noncomputable def evaluateMesaBlockCertificate :
    EvaluationCertificate clippedBlockEncoding
      (fun input => evaluateMesaBlock input.1.1.1 input.1.1.2 input.1.2 input.2) := by
  let first := evaluationPlaneCertificate startMesaEvaluation_tm_certificate 0
  let second := evaluationPlaneCertificate first 1
  let third := evaluationPlaneCertificate second 2
  let fourth := evaluationPlaneCertificate third 3
  let fifth := evaluationPlaneCertificate fourth 4
  let frame : EvaluationCertificate finishMesaEvaluationInputEncoding
      (fun input => (mesaEvaluationOracle input,
        (List.range 5).foldl (evaluationPlane input) (startMesaEvaluation input))) :=
    mesaEvaluationOracle_tm_certificate.pairConstructor fifth (fun _ _ => rfl)
  simp only [evaluateMesaBlock_eq_stages]
  exact finishMesaEvaluation_tm_certificate.comp frame

end TFNP.QuadraticKKT.Backpropagation
