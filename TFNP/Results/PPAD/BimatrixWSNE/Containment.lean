import TFNP.Problems.BimatrixWSNE.Verifier
import TFNP.Reductions.BimatrixWSNEToBimatrixNash
import TFNP.Results.PPAD.BimatrixNash.Containment

/-! # Well-supported equilibrium in unit-interval bimatrix games is in PPAD -/

namespace TFNP

open BimatrixWSNEToBimatrixNash (nashAccuracy)

theorem bimatrixWSNE_inPPAD (accuracy : Nat → Rat) (positive : ∀ n, 0 < accuracy n) :
    InPPAD (bimatrixWSNE accuracy) :=
  GeneratedBy.of_reduction
    (bimatrixNash_inPPAD (nashAccuracy accuracy) (by
      intro n
      unfold nashAccuracy
      positivity))
    ⟨bimatrixWSNEToBimatrixNashReduction accuracy positive⟩

end TFNP
