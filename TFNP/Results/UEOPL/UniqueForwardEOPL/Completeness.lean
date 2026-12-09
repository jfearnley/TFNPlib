import TFNP.Results.UEOPL.UniqueForwardEOPL.Containment
import TFNP.Results.UEOPL.UniqueForwardEOPL.Hardness

/-! # UniqueForwardEOPL is UEOPL-complete -/

namespace TFNP

theorem uniqueForwardEOPL_ueoplComplete : UEOPLComplete uniqueForwardEOPL :=
  ⟨uniqueForwardEOPL_inUEOPL, uniqueForwardEOPL_ueoplHard⟩

end TFNP
