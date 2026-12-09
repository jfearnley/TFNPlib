import TFNP.Reductions.UniqueForwardEOPLToUniqueForwardEOPLPlusOne
import TFNP.Results.UEOPL.UniqueForwardEOPLPlusOne.Containment

/-! # UniqueForwardEOPL is in UEOPL -/

namespace TFNP

theorem uniqueForwardEOPL_inUEOPL : InUEOPL uniqueForwardEOPL :=
  uniqueForwardEOPLPlusOne_inUEOPL.elim fun r => ⟨r.comp UniqueForwardEOPL.toPlusOne⟩

end TFNP
