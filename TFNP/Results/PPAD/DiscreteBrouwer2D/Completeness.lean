import TFNP.Results.PPAD.DiscreteBrouwer2D.Containment
import TFNP.Results.PPAD.DiscreteBrouwer2D.Hardness

/-! # Two-dimensional discrete Brouwer is PPAD-complete -/

namespace TFNP

theorem discreteBrouwer2D_ppadComplete : PPADComplete discreteBrouwer2D :=
  ⟨discreteBrouwer2D_inPPAD, discreteBrouwer2D_ppadHard⟩

end TFNP
