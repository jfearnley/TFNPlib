import TFNP.Results.CLS.EndOfPotentialLine.Containment
import TFNP.Results.EOPL.UniqueEndOfPotentialLine.Containment

/-! # UniqueEndOfPotentialLine is in CLS -/

namespace TFNP

theorem uniqueEndOfPotentialLine_inCLS : InCLS uniqueEndOfPotentialLine :=
  eopl_subset_cls uniqueEndOfPotentialLine_inEOPL

end TFNP
