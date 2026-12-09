import TFNP.Classes.PPA
import TFNP.Problems.Tucker.Verifier
import TFNP.Reductions.TuckerToLeaf

/-! # Tucker is in PPA via Leaf -/

namespace TFNP

theorem tucker_inPPA : InPPA tucker := ⟨Tucker.toLeaf⟩

end TFNP
