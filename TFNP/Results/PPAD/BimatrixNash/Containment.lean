import TFNP.Problems.BimatrixNash.Verifier
import TFNP.Reductions.BimatrixNashToBimatrix
import TFNP.Results.PPAD.Bimatrix.Containment

/-! # Approximate rational bimatrix equilibrium is in PPAD via exact bimatrix equilibrium -/

namespace TFNP

theorem bimatrixNash_inPPAD (accuracy : Nat → Rat)
    (nonnegative : ∀ n, 0 ≤ accuracy n) : InPPAD (bimatrixNash accuracy) :=
  GeneratedBy.of_reduction bimatrix_inPPAD ⟨bimatrixNashToBimatrixReduction accuracy nonnegative⟩

end TFNP
