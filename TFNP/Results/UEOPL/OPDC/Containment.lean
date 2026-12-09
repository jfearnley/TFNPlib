import TFNP.Problems.OPDC.Verifier
import TFNP.Reductions.OPDCToUniqueForwardEOPL
import TFNP.Results.UEOPL.UniqueForwardEOPL.Containment

/-! # One-Permutation Discrete Contraction is in UEOPL -/

namespace TFNP

theorem opdc_inUEOPL : InUEOPL opdc :=
  uniqueForwardEOPL_inUEOPL.elim fun r => ⟨r.comp opdcToUniqueForwardEOPL⟩

end TFNP
