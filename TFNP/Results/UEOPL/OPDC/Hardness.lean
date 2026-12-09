import TFNP.Problems.OPDC.Verifier
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC
import TFNP.Results.UEOPL.PaddedUniqueForwardEOPL.Hardness

/-! # OPDC is UEOPL-hard via padded forward lines -/

namespace TFNP

theorem opdc_ueoplHard : UEOPLHard opdc :=
  paddedUniqueForwardEOPL_ueoplHard.elim fun reduction => ⟨PaddedLineBisection.reduction.comp reduction⟩

end TFNP
