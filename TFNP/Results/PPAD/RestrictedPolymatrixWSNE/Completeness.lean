import TFNP.Results.PPAD.RestrictedPolymatrixWSNE.Containment
import TFNP.Results.PPAD.RestrictedPolymatrixWSNE.Hardness

/-! # PPAD-completeness of restricted additive polymatrix equilibrium -/

namespace TFNP

theorem restrictedPolymatrixWSNE_ppadComplete (ε : Rational) (nonnegative : 0 ≤ ε.toRat) (threshold : ε.toRat < 1/3) :
    PPADComplete (restrictedPolymatrixWSNE ε) :=
  ⟨restrictedPolymatrixWSNE_inPPAD ε nonnegative,restrictedPolymatrixWSNE_ppadHard ε threshold⟩

end TFNP
