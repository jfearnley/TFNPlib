import TFNP.Problems.PolymatrixWSNE.Verifier
import TFNP.Results.PPAD.RestrictedPolymatrixWSNE.Hardness
import TFNP.Reductions.RestrictedPolymatrixWSNEToPolymatrixWSNE

/-! # Additive polymatrix well-supported equilibrium is PPAD-hard -/

namespace TFNP

theorem polymatrixWSNE_ppadHard (ε : Rational) (threshold : ε.toRat < 1/3) :
    PPADHard (polymatrixWSNE ε) :=
  (restrictedPolymatrixWSNE_ppadHard ε threshold).elim fun r =>
    ⟨(restrictedPolymatrixWSNEToPolymatrixWSNEReduction ε).comp r⟩

end TFNP
