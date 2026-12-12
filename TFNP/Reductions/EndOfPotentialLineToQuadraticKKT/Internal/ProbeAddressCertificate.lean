import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitBlocks

/-! # Polynomial-time construction of the shifted address decoders -/

namespace TFNP.QuadraticKKT.Backpropagation

set_option maxRecDepth 10000 in
ptime_compile probeAddressGates as probeAddressGates

ptime_compile probeAddressWires as probeAddressWires

end TFNP.QuadraticKKT.Backpropagation
