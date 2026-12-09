import TFNP.Results.UEOPL.UniqueForwardEOPLPlusOne.Containment
import TFNP.Results.UEOPL.UniqueForwardEOPLPlusOne.Hardness

/-! # Unit-increment UniqueForwardEOPL is UEOPL-complete -/

namespace TFNP

theorem uniqueForwardEOPLPlusOne_ueoplComplete : UEOPLComplete uniqueForwardEOPLPlusOne :=
  ⟨uniqueForwardEOPLPlusOne_inUEOPL, uniqueForwardEOPLPlusOne_ueoplHard⟩

end TFNP
