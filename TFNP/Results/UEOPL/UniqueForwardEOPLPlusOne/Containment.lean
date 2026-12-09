import TFNP.Classes.UEOPL
import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine

/-! # Unit-increment UniqueForwardEOPL is in UEOPL -/

namespace TFNP

theorem uniqueForwardEOPLPlusOne_inUEOPL : InUEOPL uniqueForwardEOPLPlusOne := ⟨ForwardLinePebbling.reduction⟩

end TFNP
