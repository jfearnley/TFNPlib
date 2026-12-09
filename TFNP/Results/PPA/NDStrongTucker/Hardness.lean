import TFNP.Problems.NDStrongTucker.Verifier
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker
import TFNP.Results.PPA.TwoDimensionalStrongTucker.Hardness

/-! # ND-Strong Tucker is PPA-hard via the two-dimensional Strong Tucker problem -/

namespace TFNP

theorem ndStrongTucker_ppaHard : PPAHard ndStrongTucker :=
  twoDimensionalStrongTucker_ppaHard.elim fun r => ⟨twoDimensionalStrongTuckerToNDStrongTucker.comp r⟩

end TFNP
