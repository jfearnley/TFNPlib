import TFNP.Results.PPAD.KuhnSperner.Containment
import TFNP.Results.PPAD.KuhnSperner.Hardness

/-! # PPAD-completeness of succinct Kuhn-Sperner search -/

namespace TFNP

theorem kuhnSperner_ppadComplete : PPADComplete kuhnSperner := ⟨kuhnSperner_inPPAD,kuhnSperner_ppadHard⟩

end TFNP
