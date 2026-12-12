import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CoefficientBlockCertificate

/-! # Polynomial-time construction of the three terms of an affine plane -/

namespace TFNP.QuadraticKKT.Backpropagation

ptime_encoding planeBlockInputEncoding : ((Nat × (Nat × Nat × Nat)) × Nat) × List Nat

set_option maxRecDepth 10000 in
ptime_compile planeBlock as planeBlock

end TFNP.QuadraticKKT.Backpropagation
