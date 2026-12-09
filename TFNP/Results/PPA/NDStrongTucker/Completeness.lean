import TFNP.Results.PPA.NDStrongTucker.Containment
import TFNP.Results.PPA.NDStrongTucker.Hardness

/-! # ND-Strong Tucker is PPA-complete -/

namespace TFNP

theorem ndStrongTucker_ppaComplete : PPAComplete ndStrongTucker :=
  ⟨ndStrongTucker_inPPA, ndStrongTucker_ppaHard⟩

end TFNP
