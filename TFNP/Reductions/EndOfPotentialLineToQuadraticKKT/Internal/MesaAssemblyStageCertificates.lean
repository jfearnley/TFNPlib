import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitProgram
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CoefficientBlockCertificate

/-! # Certificates for joining the sector blocks -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing

def parityArguments (input : AssemblyState × (MesaOracle × BooleanCircuit)) :
    (MesaOracle × BooleanCircuit) × Nat :=
  (input.2, input.1.2.1)

ptime_encoding assemblyStateEncoding : AssemblyState
ptime_encoding assemblySectorInputEncoding : AssemblyState × (MesaOracle × BooleanCircuit)
ptime_encoding parityArgumentsEncoding : (MesaOracle × BooleanCircuit) × Nat
ptime_encoding appendSectorInputEncoding : AssemblyState × ClippedBlock
ptime_encoding affineGateListEncoding : List AffineGate

ptime_compile_compact parityArguments
ptime_compile_compact appendSector as appendSector
ptime_compile_compact finishAssembly as finishAssembly

end TFNP.QuadraticKKT.Backpropagation
