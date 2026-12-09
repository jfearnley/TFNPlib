import TFNP.Problems.PolymatrixWSNE.Verifier
import TFNP.Results.PPAD.LinearFixpoint.Containment
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint

/-! # Additive polymatrix well-supported equilibrium is in PPAD -/

namespace TFNP

theorem polymatrixWSNE_inPPAD (ε : Rational) (nonnegative : 0 ≤ ε.toRat) :
    InPPAD (polymatrixWSNE ε) :=
  linearFixpoint_inPPAD.elim fun r =>
    ⟨r.comp (polymatrixWSNEToLinearFixpointReduction ε nonnegative)⟩

end TFNP
