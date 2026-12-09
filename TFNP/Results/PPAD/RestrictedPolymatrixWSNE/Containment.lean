import TFNP.Problems.RestrictedPolymatrixWSNE.Verifier
import TFNP.Results.PPAD.PolymatrixWSNE.Containment
import TFNP.Reductions.RestrictedPolymatrixWSNEToPolymatrixWSNE

/-! # Well-supported equilibrium of the restricted polymatrix games is in PPAD -/

namespace TFNP

theorem restrictedPolymatrixWSNE_inPPAD (ε : Rational) (nonnegative : 0 ≤ ε.toRat) :
    InPPAD (restrictedPolymatrixWSNE ε) :=
  (polymatrixWSNE_inPPAD ε nonnegative).elim fun r =>
    ⟨r.comp (restrictedPolymatrixWSNEToPolymatrixWSNEReduction ε)⟩

end TFNP
