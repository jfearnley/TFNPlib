import TFNP.Results.PPAD.StrongSperner.Containment
import TFNP.Results.PPAD.StrongSperner.Hardness

/-! # PPAD-completeness of StrongSperner -/

namespace TFNP

theorem strongSperner_ppadComplete :
    PPADComplete strongSperner :=
  ⟨strongSperner_inPPAD,strongSperner_ppadHard⟩

end TFNP
