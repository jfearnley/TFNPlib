import TFNP.Results.PPAD.Brouwer.Containment
import TFNP.Results.PPAD.Brouwer.Hardness

/-! # PPAD-completeness of mesh Brouwer search -/

namespace TFNP

theorem brouwer_ppadComplete : PPADComplete brouwer := ⟨brouwer_inPPAD,brouwer_ppadHard⟩

end TFNP
