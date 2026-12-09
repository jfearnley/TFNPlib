import TFNP.Results.UEOPL.UniqueEndOfPotentialLine.Containment
import TFNP.Results.UEOPL.UniqueEndOfPotentialLine.Hardness

/-! # UEOPL-completeness of UniqueEndOfPotentialLine -/

namespace TFNP

theorem uniqueEndOfPotentialLine_ueoplComplete : UEOPLComplete uniqueEndOfPotentialLine :=
  ⟨uniqueEndOfPotentialLine_inUEOPL, uniqueEndOfPotentialLine_ueoplHard⟩

end TFNP
