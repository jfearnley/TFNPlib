import TFNP.Reductions.TwoDimensionalTuckerToTwoDimensionalStrongTucker
import TFNP.Results.PPA.TwoDimensionalTucker.Hardness

/-! # Two-dimensional Strong Tucker is PPA-hard via two-dimensional Tucker -/

namespace TFNP

theorem twoDimensionalStrongTucker_ppaHard : PPAHard twoDimensionalStrongTucker :=
  twoDimensionalTucker_ppaHard.elim fun r => ⟨Tucker.squareToStrongSquare.comp r⟩

end TFNP
