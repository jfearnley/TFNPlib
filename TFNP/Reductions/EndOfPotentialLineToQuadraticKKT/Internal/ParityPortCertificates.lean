import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaAssemblyStageCertificates
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeMedianCertificate

/-! # Certified inputs and outputs of a parity-sector assembly -/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanCircuit StaircaseSmoothing

abbrev ParityInput := (MesaOracle × BooleanCircuit) × Nat

abbrev ProbeSource := MesaOracle × NandNetlist

def parityOracle (input : ParityInput) : MesaOracle := input.1.1

def parityCircuit (input : ParityInput) : BooleanCircuit := input.1.2

def startParity (input : ParityInput) : AssemblyState := ([], input.2, [])

def medianArguments (state : AssemblyState) : Nat × List Nat := state.2

def probeGates (state : AssemblyState) : List AffineGate := state.1

ptime_encoding probeSourceEncoding : ProbeSource
ptime_encoding probeShiftStateEncoding : Nat × AssemblyState

set_option maxRecDepth 10000

ptime_compile_compact parityOracle
ptime_compile_compact parityCircuit
ptime_compile_compact startParity
ptime_compile_compact medianArguments
ptime_compile_compact probeGates

end TFNP.QuadraticKKT.Backpropagation
