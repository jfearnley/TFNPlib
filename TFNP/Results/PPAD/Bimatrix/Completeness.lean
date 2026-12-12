import TFNP.Results.PPAD.Bimatrix.Containment
import TFNP.Results.PPAD.Bimatrix.Hardness

/-!
# PPAD-completeness of exact rational bimatrix equilibrium

Containment follows by reduction to LinearFixpoint. Hardness follows by
reduction from the restricted {0,1,2,8} bimatrix game.
-/

namespace TFNP

theorem bimatrix_ppadComplete : PPADComplete bimatrix :=
  ⟨bimatrix_inPPAD, bimatrix_ppadHard⟩

end TFNP
