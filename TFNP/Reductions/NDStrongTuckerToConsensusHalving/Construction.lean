import TFNP.Problems.ConsensusHalving.FixedTolerance
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.SampleAxes
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedCircuit

/-! # The replicated valuation instance and its recovery map

## References

Deligkas, Fearnley, Hollender and Melissourgos, Section 5 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP.NDStrongTucker

open PTime.Encoding

abbrev CircuitInput := Nat × BooleanCircuit
abbrev Simulation := List SimulatedGate × List Nat
abbrev AgentInput := List Unit × Simulation
abbrev RecoverySeed := Instance × ConsensusHalving.Answer
abbrev RecoveryInput := List Unit × RecoverySeed

def compileValuationCircuit (input : CircuitInput) : Simulation := compileSimulatedCircuit input.1 input.2

def makeAgents (input : AgentInput) : List ConsensusHalving.Agent :=
  constructionAgents input.1.length input.2.1 input.2.2

def gateAxes (input : Simulation) : List Unit := input.1.map (fun _ => ())

def dimension (x : Instance) : Nat := x.bounds.length

def verifyRecovery : RecoveryInput → Answer
  | (gates, x, .cuts cuts) =>
    let layout : Layout := ⟨x.bounds.length, gates.length⟩
    if valid x then recoverFromSamplesChecked x layout cuts (samplesOnAxes x layout cuts) else .invalidInstance
  | (_, _, .invalidInstance) => .invalidInstance

noncomputable def valuationCircuit (x : Instance) : Simulation := compileValuationCircuit (dimension x, roundedCircuit x)

noncomputable def valuationAgents (x : Instance) : List ConsensusHalving.Agent := makeAgents (labelAxes x, valuationCircuit x)

noncomputable def recoverValuation (input : RecoverySeed) : Answer :=
  verifyRecovery (gateAxes (valuationCircuit input.1), input)

theorem recoverValuation_correct {epsilon : Rational} (epsilonPos : 0 < epsilon.denominator)
    (epsilonNumerator : 0 < epsilon.numerator) (small : epsilon.toRat < 1 / 5)
    (x : Instance) (answer : ConsensusHalving.Answer)
    (solution : ConsensusHalving.IsSolution (ConsensusHalving.atTolerance epsilon (valuationAgents x)) answer) :
    IsSolution x (recoverValuation (x, answer)) := by
  by_cases good : valid x = true
  · obtain ⟨shape, _⟩ := Bool.and_eq_true_iff.mp good
    let seed := (sampleAxes x).map fun _ => false
    have ⟨circuitValid, width, outputs, _⟩ := roundedCircuit_correct good seed (List.length_map _)
    have dims : 2 ≤ x.bounds.length := of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1
    have positive : 0 < x.bounds.length := by omega
    have ⟨ready, outputFits⟩ := simulatedCircuit_fits positive circuitValid (width.trans (sampleAxes_length x))
    have agents : (valuationAgents x).all ConsensusHalving.agentValid = true := by
      simpa only [valuationAgents, makeAgents, labelAxes, List.length_map, valuationCircuit, compileValuationCircuit,
        compileSimulatedCircuit_eq, dimension] using
        constructionAgents_valid positive ready outputFits
    have constructed : (ConsensusHalving.atTolerance epsilon (valuationAgents x)).valid = true := by
      simp [ConsensusHalving.atTolerance, ConsensusHalving.Instance.valid, agents, epsilonPos, epsilonNumerator]
    cases answer with
    | invalidInstance => simp [ConsensusHalving.IsSolution, ConsensusHalving.check, constructed] at solution
    | cuts cuts =>
      simp only [ConsensusHalving.IsSolution, ConsensusHalving.check, Bool.and_eq_true, decide_eq_true_eq] at solution
      have ⟨⟨⟨_, count⟩, ordered⟩, balance⟩ := solution
      simp only [ConsensusHalving.atTolerance, valuationAgents, makeAgents, labelAxes, List.length_map, valuationCircuit,
        compileValuationCircuit, compileSimulatedCircuit_eq, dimension] at count balance
      have recover := recoverSamples_correct good circuitValid width outputs
        (fun p size => (roundedCircuit_correct good p size).2.2.2) epsilonPos small ordered count
        (List.all_eq_true.mp balance)
      have samplesCorrect := samplesOnAxes_eq (x := x)
        (layout := ⟨x.bounds.length, (simulatedCircuit x.bounds.length (roundedCircuit x)).1.length⟩) rfl cuts
      simpa only [recoverValuation, verifyRecovery, good, ↓reduceIte, gateAxes, List.length_map, dimension, valuationCircuit,
        compileValuationCircuit, compileSimulatedCircuit_eq, recoverFromSamplesChecked_eq good, samplesCorrect, recoverSamples] using recover
  · cases answer <;> simp [recoverValuation, verifyRecovery, good, IsSolution, check]

end TFNP.NDStrongTucker
