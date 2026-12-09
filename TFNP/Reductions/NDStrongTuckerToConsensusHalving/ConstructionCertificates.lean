import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RecoveryProgram
import TFNP.Data.Circuit.NandCompilation

/-! # Polynomial-time valuation and solution maps -/

namespace TFNP.NDStrongTucker

open PTime PTime.Encoding PTime.TM

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private abbrev RoutedInput := Nat × BooleanCircuit.RoutedNand

private def circuitDimension (input : CircuitInput) : Nat := input.1

private def sourceCircuit (input : CircuitInput) : BooleanCircuit := input.2

private def recoveryInstance (input : RecoverySeed) : Instance := input.1

private def attachSimulation (input : RoutedInput) : Simulation :=
  (input.2.1.map (valuationGate (Layout.rowLength ⟨input.1, 0⟩)), input.2.2)

ptime_encoding routedInputEncoding : RoutedInput
ptime_compile_compact [
  attachSimulation as consensusAttachSimulation,
  circuitDimension,
  sourceCircuit,
  recoveryInstance
]

private noncomputable def compileValuationCircuitCertificate :
    @Certificate CircuitInput (fun _ => Simulation) circuitInputEncoding (fun _ => simulationEncoding) compileValuationCircuit := by
  let routedFrame : PairInput (inferInstance : BinaryEncoding Nat) BooleanCircuit.routedNandEncoding :=
    PairInput.ofCanonical routedInputEncoding (by
      intro n c
      change constructor 0 (encodeNat n ++ (BooleanCircuit.routedNandEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  let circuit := (BooleanCircuit.routeNand_tm_certificate.comp BooleanCircuit.lowerToNand_tm_certificate).comp sourceCircuit_tm_certificate
  exact (routedFrame.adapt consensusAttachSimulation_tm_certificate).comp (PairCertificate.pair circuitDimension_tm_certificate circuit)

private noncomputable def dimensionCertificate :
    @Certificate Instance (fun _ => Nat) Tucker.Instance.binaryEncoding (fun _ => inferInstance) dimension :=
  consensusDimension_tm_certificate

private noncomputable def valuationCircuitCertificate :
    @Certificate Instance (fun _ => Simulation) Tucker.Instance.binaryEncoding (fun _ => simulationEncoding) valuationCircuit := by
  let frame : PairInput (inferInstance : BinaryEncoding Nat) BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical circuitInputEncoding (by
      intro n c
      change constructor 0 (encodeNat n ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  exact (frame.adapt compileValuationCircuitCertificate).comp
    (PairCertificate.pair dimensionCertificate roundedCircuitCertificate)

private noncomputable def agentInputCertificate :
    @Certificate Instance (fun _ => AgentInput) Tucker.Instance.binaryEncoding
      (fun _ => agentInputEncoding) (fun x => (labelAxes x, valuationCircuit x)) := by
  let frame : PairInput CircuitClock.axisEncoding simulationEncoding :=
    PairInput.ofCanonical agentInputEncoding (by
      intro axes c
      change constructor 0 (CircuitClock.axisEncoding.encode axes ++ (simulationEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt (Certificate.identity agentInputEncoding)).comp
    (PairCertificate.pair consensusLabelAxes_tm_certificate valuationCircuitCertificate)

noncomputable def valuationAgentsCertificate :
    @Certificate Instance (fun _ => List ConsensusHalving.Agent) Tucker.Instance.binaryEncoding
      (fun _ => ConsensusHalving.agentsEncoding) valuationAgents :=
  consensusAgents_tm_certificate.comp agentInputCertificate

def recoverySeedFraming : PairInput Tucker.Instance.binaryEncoding ConsensusHalving.Answer.binaryEncoding :=
  PairInput.ofCanonical recoverySeedEncoding (by
    intro x a
    change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (ConsensusHalving.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

noncomputable def recoverValuationCertificate :
    @Certificate RecoverySeed (fun _ => Answer) recoverySeedEncoding (fun _ => Tucker.Answer.binaryEncoding) recoverValuation := by
  let frame : PairInput CircuitClock.axisEncoding recoverySeedEncoding :=
    PairInput.ofCanonical recoveryInputEncoding (by
      intro gates seed
      change constructor 0 (CircuitClock.axisEncoding.encode gates ++ (recoverySeedEncoding.encode seed ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let axes := consensusGateAxes_tm_certificate.comp (valuationCircuitCertificate.comp recoveryInstance_tm_certificate)
  exact (frame.adapt consensusRecovery_tm_certificate).comp (PairCertificate.pair axes (Certificate.identity recoverySeedEncoding))

end TFNP.NDStrongTucker
