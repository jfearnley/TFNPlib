import TFNP.Results.EOPL.UniqueEndOfPotentialLine.Containment

/-! # UniqueEndOfPotentialLine is in PPAD via EOPL -/

namespace TFNP

theorem uniqueEndOfPotentialLine_inPPAD : InPPAD uniqueEndOfPotentialLine :=
  eopl_subset_ppad uniqueEndOfPotentialLine_inEOPL

end TFNP
