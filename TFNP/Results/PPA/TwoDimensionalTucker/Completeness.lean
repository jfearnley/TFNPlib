import TFNP.Results.PPA.TwoDimensionalTucker.Containment
import TFNP.Results.PPA.TwoDimensionalTucker.Hardness

/-! # Two-dimensional Tucker is PPA-complete -/

namespace TFNP

theorem twoDimensionalTucker_ppaComplete : PPAComplete twoDimensionalTucker :=
  ⟨twoDimensionalTucker_inPPA, twoDimensionalTucker_ppaHard⟩

end TFNP
