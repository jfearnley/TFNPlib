import TFNP.Results.PPAD.PolymatrixWSNE.Containment
import TFNP.Results.PPAD.PolymatrixWSNE.Hardness

/-! # PPAD-completeness of additive polymatrix equilibrium -/

namespace TFNP

theorem polymatrixWSNE_ppadComplete (ε : Rational) (nonnegative : 0 ≤ ε.toRat) (threshold : ε.toRat < 1/3) :
    PPADComplete (polymatrixWSNE ε) :=
  ⟨polymatrixWSNE_inPPAD ε nonnegative,polymatrixWSNE_ppadHard ε threshold⟩

end TFNP
