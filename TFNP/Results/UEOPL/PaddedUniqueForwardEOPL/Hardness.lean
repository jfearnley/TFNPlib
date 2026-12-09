import TFNP.Problems.PaddedUniqueForwardEOPL.Verifier
import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL
import TFNP.Results.UEOPL.UniqueForwardEOPLPlusOne.Hardness

/-! # PaddedUniqueForwardEOPL is UEOPL-hard via UniqueForwardEOPLPlusOne -/

namespace TFNP

theorem paddedUniqueForwardEOPL_ueoplHard : UEOPLHard paddedUniqueForwardEOPL :=
  uniqueForwardEOPLPlusOne_ueoplHard.elim fun r => ⟨ForwardLinePadding.reduction.comp r⟩

end TFNP
