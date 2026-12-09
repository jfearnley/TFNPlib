import TFNP.Reductions.TwoDimensionalTuckerToTucker
import TFNP.Results.PPA.Tucker.Containment

/-! # Two-dimensional Tucker is in PPA via Tucker -/

namespace TFNP

theorem twoDimensionalTucker_inPPA : InPPA twoDimensionalTucker :=
  tucker_inPPA.elim fun r => ⟨r.comp Tucker.squareToGrid⟩

end TFNP
