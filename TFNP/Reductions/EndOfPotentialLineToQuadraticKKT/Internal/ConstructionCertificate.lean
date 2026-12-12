import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.QuadraticConstruction

/-! # Polynomial-time assembly of the sparse quadratic penalty -/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding

def compilePenalty (input : List AffineGate × Rational × Rational) : Instance :=
  buildQuadratic input.1 input.2.1 input.2.2

ptime_encoding penaltyInputEncoding : List AffineGate × Rational × Rational
ptime_compile_compact compilePenalty

end TFNP.QuadraticKKT.Backpropagation
