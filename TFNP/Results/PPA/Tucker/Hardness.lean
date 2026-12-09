import TFNP.Reductions.TwoDimensionalTuckerToTucker
import TFNP.Results.PPA.TwoDimensionalTucker.Hardness

/-! # Tucker is PPA-hard via two-dimensional Tucker -/

namespace TFNP

theorem tucker_ppaHard : PPAHard tucker :=
  twoDimensionalTucker_ppaHard.elim fun r => ⟨Tucker.squareToGrid.comp r⟩

end TFNP
