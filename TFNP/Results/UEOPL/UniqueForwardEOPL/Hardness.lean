import TFNP.Classes.UEOPL
import TFNP.Reductions.UniqueEndOfPotentialLineToUniqueForwardEOPL

/-! # UniqueForwardEOPL is UEOPL-hard -/

namespace TFNP

theorem uniqueForwardEOPL_ueoplHard : UEOPLHard uniqueForwardEOPL :=
  ⟨uniqueEndOfPotentialLineToUniqueForwardEOPLReduction⟩

end TFNP
