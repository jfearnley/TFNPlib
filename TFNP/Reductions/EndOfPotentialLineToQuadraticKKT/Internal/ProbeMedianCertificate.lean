import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CoefficientBlockCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitProgram

/-! # Polynomial-time construction of the median among five probes -/

namespace TFNP.QuadraticKKT.Backpropagation

ptime_encoding medianArgumentsEncoding : Nat × List Nat

set_option maxRecDepth 10000 in
ptime_compile probeMedianBlock as probeMedianBlock

end TFNP.QuadraticKKT.Backpropagation
