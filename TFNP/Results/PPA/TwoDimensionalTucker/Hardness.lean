import TFNP.Classes.PPA
import TFNP.Problems.Tucker.Verifier
import TFNP.Reductions.LeafToTwoDimensionalTucker

/-! # Two-dimensional Tucker is PPA-hard via Leaf -/

namespace TFNP

theorem twoDimensionalTucker_ppaHard : PPAHard twoDimensionalTucker :=
  ⟨LeafToTwoDimensionalTucker.reduction⟩

end TFNP
