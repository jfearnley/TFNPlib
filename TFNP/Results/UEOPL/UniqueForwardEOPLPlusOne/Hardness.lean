import TFNP.Reductions.UniqueForwardEOPLToUniqueForwardEOPLPlusOne
import TFNP.Results.UEOPL.UniqueForwardEOPL.Hardness

/-! # Unit-increment UniqueForwardEOPL is UEOPL-hard -/

namespace TFNP

theorem uniqueForwardEOPLPlusOne_ueoplHard : UEOPLHard uniqueForwardEOPLPlusOne :=
  HardFor.of_reduction uniqueForwardEOPL_ueoplHard ⟨UniqueForwardEOPL.toPlusOne⟩

end TFNP
