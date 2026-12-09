import TFNP.Results.PPA.TwoDimensionalStrongTucker.Containment
import TFNP.Results.PPA.TwoDimensionalStrongTucker.Hardness

/-! # Two-dimensional Strong Tucker is PPA-complete -/

namespace TFNP

theorem twoDimensionalStrongTucker_ppaComplete : PPAComplete twoDimensionalStrongTucker :=
  ⟨twoDimensionalStrongTucker_inPPA, twoDimensionalStrongTucker_ppaHard⟩

end TFNP
