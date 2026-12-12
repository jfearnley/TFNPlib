import TFNP.Results.PPAD.PathPolymatrixNash.Containment
import TFNP.Results.PPAD.PathPolymatrixNash.Hardness

/-! # Exact Nash equilibrium on a path with at most 400 actions is PPAD-complete -/

namespace TFNP

theorem pathPolymatrixNash_ppadComplete : PPADComplete (pathPolymatrixNash 400) :=
  ⟨pathPolymatrixNash_inPPAD 400, pathPolymatrixNash_ppadHard⟩

end TFNP
