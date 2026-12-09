import TFNP.Results.PPAD.LinearFixpoint.Containment
import TFNP.Results.PPAD.LinearFixpoint.Hardness

/-! # PPAD-completeness of linear fixed points -/

namespace TFNP

theorem linearFixpoint_ppadComplete :
    PPADComplete linearFixpoint :=
  ⟨linearFixpoint_inPPAD,linearFixpoint_ppadHard⟩

end TFNP
