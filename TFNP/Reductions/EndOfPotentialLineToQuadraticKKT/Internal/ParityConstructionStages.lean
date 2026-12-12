import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeConstructionStages
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityPortCertificates

/-! # Set up the five shifted probes of a parity sector -/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanCircuit StaircaseSmoothing

def shiftedProbeArguments (input : ProbeSource × Nat × AssemblyState) : ProbeInput :=
  ((input.1, input.2.1), input.2.2.2.1)

def evaluateParityProbe (input : ProbeSource) (state : AssemblyState) (shift : Nat) : AssemblyState :=
  let args := shiftedProbeArguments (input, shift, state)
  appendSector (state, probeBlock args.1.1.1 args.1.1.2 args.1.2 args.2)

attribute [local irreducible] probeBlock probeMedianBlock assembleNandNetlist in
theorem parityBlock_eq_stages (input : ParityInput) :
    parityBlock input.1.1 input.1.2 input.2 =
      let source := (parityOracle input, (parityCircuit input).assembleNandNetlist)
      let probes := (List.range 5).foldl (evaluateParityProbe source) (startParity input)
      let args := medianArguments probes
      closeProbe (probeGates probes, probeMedianBlock args.1 args.2) := rfl

ptime_encoding shiftedProbeInputEncoding : ProbeSource × Nat × AssemblyState

set_option maxRecDepth 10000 in
ptime_compile_compact shiftedProbeArguments

end TFNP.QuadraticKKT.Backpropagation
