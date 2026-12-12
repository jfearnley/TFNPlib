import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitBlocks

/-! # Polynomial-time construction of a dyadic coefficient block -/

namespace TFNP.QuadraticKKT.Backpropagation

ptime_encoding coefficientBlockInputEncoding : ((Nat × Option Nat) × List Nat) × Nat
ptime_encoding clippedBlockEncoding : ClippedBlock

set_option maxRecDepth 8000 in
ptime_compile coefficientBlock as coefficientBlock

end TFNP.QuadraticKKT.Backpropagation
