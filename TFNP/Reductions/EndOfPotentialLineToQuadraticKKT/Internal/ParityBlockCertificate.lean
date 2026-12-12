import TFNP.Data.Circuit.NandCompilation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityConstructionStages
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeBlockCertificate

/-! # Compose a polynomial-time machine for an entire parity sector -/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding PTime.TM BooleanCircuit

private abbrev ParityCertificate (encoding : BinaryEncoding β) (f : ParityInput → β) :=
  @Certificate ParityInput (fun _ => β) parityArgumentsEncoding (fun _ => encoding) f

attribute [local irreducible] assembleNandNetlist probeBlock probeMedianBlock
  probeBlockCertificate shiftedProbeArguments_tm_certificate appendSector_tm_certificate

set_option maxHeartbeats 2000000 in
private theorem shiftedProbeInput_layout (source : ProbeSource) (suffix : Nat × AssemblyState) :
    shiftedProbeInputEncoding.encode (source, suffix) = constructor 0
      (probeSourceEncoding.encode source ++ (probeShiftStateEncoding.encode suffix ++ [])) := by
  rcases source with ⟨oracle, net⟩
  rcases suffix with ⟨shift, gates, next, outputs⟩
  rfl

set_option maxHeartbeats 2000000 in
private noncomputable def parityProbeCertificate {source : ParityInput → ProbeSource}
    {state : ParityInput → AssemblyState} (oracle : ParityCertificate probeSourceEncoding source)
    (prev : ParityCertificate assemblyStateEncoding state) (shift : Nat) :
    ParityCertificate assemblyStateEncoding (fun x => evaluateParityProbe (source x) (state x) shift) := by
  let index := LinearFixpoint.constantCertificate parityArgumentsEncoding natBinaryEncoding shift
  let partialInput : ParityCertificate probeShiftStateEncoding (fun input => (shift, state input)) :=
    index.pairConstructor prev (fun _ _ => rfl)
  let prepare : ParityCertificate shiftedProbeInputEncoding
      (fun input => (source input, shift, state input)) :=
    oracle.pairConstructor partialInput shiftedProbeInput_layout
  let args : ParityCertificate probeInputEncoding
      (shiftedProbeArguments ∘ fun input => (source input, shift, state input)) :=
    Certificate.comp shiftedProbeArguments_tm_certificate prepare
  let makeProbe := fun (input : ProbeInput) => probeBlock input.1.1.1 input.1.1.2 input.1.2 input.2
  let fromSource := fun input => shiftedProbeArguments (source input, shift, state input)
  let probe : ParityCertificate clippedBlockEncoding (makeProbe ∘ fromSource) :=
    Certificate.comp (f := fromSource) (g := makeProbe) probeBlockCertificate args
  let frame : ParityCertificate appendSectorInputEncoding
      (fun input => (state input, makeProbe (fromSource input))) :=
    prev.pairConstructor probe (fun _ _ => rfl)
  change ParityCertificate assemblyStateEncoding
    (appendSector ∘ fun input => (state input, makeProbe (fromSource input)))
  exact Certificate.comp appendSector_tm_certificate frame

attribute [local irreducible] parityProbeCertificate evaluateParityProbe
  lowerToNand_tm_certificate parityCircuit_tm_certificate parityOracle_tm_certificate startParity_tm_certificate
  probeMedianBlock_tm_certificate medianArguments_tm_certificate probeGates_tm_certificate closeProbe_tm_certificate

private def paritySchedule (input : ParityInput) : AssemblyState :=
  (List.range 5).foldl (evaluateParityProbe (parityOracle input, (parityCircuit input).assembleNandNetlist))
    (startParity input)

set_option maxHeartbeats 5000000 in
private noncomputable def parityScheduleCertificate :
    ParityCertificate assemblyStateEncoding paritySchedule := by
  let net : ParityCertificate NandNetlist.binaryEncoding (assembleNandNetlist ∘ parityCircuit) :=
    Certificate.comp lowerToNand_tm_certificate parityCircuit_tm_certificate
  let oracle : ParityCertificate probeSourceEncoding (fun x => (parityOracle x, (parityCircuit x).assembleNandNetlist)) :=
    parityOracle_tm_certificate.pairConstructor net (fun _ _ => rfl)
  let first := parityProbeCertificate oracle startParity_tm_certificate 0
  let second := parityProbeCertificate oracle first 1
  let third := parityProbeCertificate oracle second 2
  let fourth := parityProbeCertificate oracle third 3
  let fifth := parityProbeCertificate oracle fourth 4
  exact fifth

attribute [local irreducible] parityScheduleCertificate

private def scheduledMedianInput (input : ParityInput) : Nat × List Nat :=
  medianArguments (paritySchedule input)

private def buildMedian (input : Nat × List Nat) : ClippedBlock :=
  probeMedianBlock input.1 input.2

private def scheduledMedian (input : ParityInput) : ClippedBlock :=
  buildMedian (scheduledMedianInput input)

private def scheduledProbeGates (input : ParityInput) : List AffineGate :=
  probeGates (paritySchedule input)

private def parityOutputInput (input : ParityInput) : List AffineGate × ClippedBlock :=
  (scheduledProbeGates input, scheduledMedian input)

set_option maxHeartbeats 1500000 in
private noncomputable def scheduledMedianInputCertificate :
    ParityCertificate medianArgumentsEncoding scheduledMedianInput :=
  Certificate.comp (f := paritySchedule) (g := medianArguments)
    medianArguments_tm_certificate parityScheduleCertificate

set_option maxHeartbeats 1500000 in
private noncomputable def scheduledMedianCertificate :
    ParityCertificate clippedBlockEncoding scheduledMedian :=
  Certificate.comp (f := scheduledMedianInput) (g := buildMedian)
    probeMedianBlock_tm_certificate scheduledMedianInputCertificate

set_option maxHeartbeats 1500000 in
private noncomputable def scheduledProbeGatesCertificate :
    ParityCertificate affineGateListEncoding scheduledProbeGates :=
  Certificate.comp (f := paritySchedule) (g := probeGates)
    probeGates_tm_certificate parityScheduleCertificate

attribute [local irreducible] scheduledMedianCertificate scheduledProbeGatesCertificate

set_option maxHeartbeats 1500000 in
private noncomputable def parityOutputInputCertificate :
    ParityCertificate closeProbeInputEncoding parityOutputInput :=
  scheduledProbeGatesCertificate.pairConstructor scheduledMedianCertificate (fun _ _ => rfl)

private theorem parityBlock_eq_close (input : ParityInput) :
    parityBlock input.1.1 input.1.2 input.2 = closeProbe (parityOutputInput input) :=
  parityBlock_eq_stages input

attribute [local irreducible] parityOutputInputCertificate

set_option maxHeartbeats 1500000 in
noncomputable def parityBlockCertificate :
    ParityCertificate clippedBlockEncoding
      (fun input => parityBlock input.1.1 input.1.2 input.2) := by
  rw [show (fun input : ParityInput => parityBlock input.1.1 input.1.2 input.2) =
      closeProbe ∘ parityOutputInput from funext parityBlock_eq_close]
  exact Certificate.comp (f := parityOutputInput) (g := closeProbe)
    closeProbe_tm_certificate parityOutputInputCertificate

end TFNP.QuadraticKKT.Backpropagation
