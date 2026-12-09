import TFNP.Results.EOPL.UniqueEndOfPotentialLine.Containment

/-! # UniqueEndOfPotentialLine is in PLS via EOPL -/

namespace TFNP

theorem uniqueEndOfPotentialLine_inPLS : InPLS uniqueEndOfPotentialLine :=
  eopl_subset_pls uniqueEndOfPotentialLine_inEOPL

end TFNP
