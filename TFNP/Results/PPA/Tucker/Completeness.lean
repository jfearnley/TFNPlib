import TFNP.Results.PPA.Tucker.Containment
import TFNP.Results.PPA.Tucker.Hardness

/-! # Tucker is PPA-complete -/

namespace TFNP

theorem tucker_ppaComplete : PPAComplete tucker := ⟨tucker_inPPA, tucker_ppaHard⟩

end TFNP
