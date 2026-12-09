import TFNP.Reductions.TwoDimensionalStrongTuckerToTwoDimensionalTucker
import TFNP.Results.PPA.TwoDimensionalTucker.Containment

/-! # Two-dimensional Strong Tucker is in PPA via two-dimensional Tucker -/

namespace TFNP

theorem twoDimensionalStrongTucker_inPPA : InPPA twoDimensionalStrongTucker :=
  twoDimensionalTucker_inPPA.elim fun r => ⟨r.comp Tucker.strongSquareToSquare⟩

end TFNP
