import TFNP.Problems.RestrictedPolymatrixWSNE.Verifier

/-! # PTime verifier for the one-quarter instance of the WSNE family -/

namespace TFNP.RestrictedPolymatrixWSNE

def quarter : Rational := ⟨1, 4⟩

abbrev quarterVerifier : Verifier (problem quarter) := verifier quarter

end TFNP.RestrictedPolymatrixWSNE

namespace TFNP

abbrev restrictedPolymatrixWSNEQuarter : FNPProblem :=
  restrictedPolymatrixWSNE RestrictedPolymatrixWSNE.quarter

end TFNP
