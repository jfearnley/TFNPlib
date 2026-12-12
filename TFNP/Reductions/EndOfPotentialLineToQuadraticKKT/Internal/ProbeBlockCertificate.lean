import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.EvaluateMesaBlockCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeConstructionStages

/-! # Compose the polynomial-time construction of a shifted mesa probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding PTime.TM

private abbrev ProbeCertificate (encoding : BinaryEncoding β) (f : ProbeInput → β) :=
  @Certificate ProbeInput (fun _ => β) probeInputEncoding (fun _ => encoding) f

attribute [local irreducible] evaluateMesaBlock prepareProbe closeProbe

set_option maxHeartbeats 2000000 in
noncomputable def probeBlockCertificate :
    ProbeCertificate clippedBlockEncoding
      (fun input => probeBlock input.1.1.1 input.1.1.2 input.1.2 input.2) := by
  let priorGates : ProbeCertificate affineGateListEncoding (probePrefix ∘ prepareProbe) :=
    probePrefix_tm_certificate.comp prepareProbe_tm_certificate
  let args : ProbeCertificate mesaEvaluationInputEncoding (probeEvaluationInput ∘ prepareProbe) :=
    probeEvaluationInput_tm_certificate.comp prepareProbe_tm_certificate
  let evaluate := fun input : MesaEvaluationInput =>
    evaluateMesaBlock input.1.1.1 input.1.1.2 input.1.2 input.2
  let planes : ProbeCertificate clippedBlockEncoding (evaluate ∘ probeEvaluationInput ∘ prepareProbe) :=
    Certificate.comp (f := probeEvaluationInput ∘ prepareProbe) (g := evaluate) evaluateMesaBlockCertificate args
  let frame : ProbeCertificate closeProbeInputEncoding
      (fun input => ((prepareProbe input).1, evaluate (prepareProbe input).2)) :=
    priorGates.pairConstructor planes (fun _ _ => rfl)
  simp only [probeBlock_eq_stages]
  exact closeProbe_tm_certificate.comp frame

end TFNP.QuadraticKKT.Backpropagation
