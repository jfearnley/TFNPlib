import TFNP.Problems.BimatrixNash.Verifier
import TFNP.Reductions.BimatrixNashToLinearFixpoint
import TFNP.Results.PPAD.LinearFixpoint.Containment

/-! # Approximate rational bimatrix equilibrium is in PPAD via LinearFixpoint -/

namespace TFNP

theorem bimatrixNash_inPPAD (accuracy : Nat → Rat)
    (nonnegative : ∀ n, 0 ≤ accuracy n) : InPPAD (bimatrixNash accuracy) :=
  GeneratedBy.of_reduction linearFixpoint_inPPAD ⟨bimatrixNashToLinearFixpointReduction accuracy nonnegative⟩

end TFNP
