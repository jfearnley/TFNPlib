import TFNP.Results.PPA.Leaf.Containment
import TFNP.Results.PPA.Leaf.Hardness

/-! # PPA-completeness of Leaf -/

namespace TFNP

theorem leaf_ppaComplete : PPAComplete leaf :=
  ⟨leaf_inPPA, leaf_ppaHard⟩

end TFNP
