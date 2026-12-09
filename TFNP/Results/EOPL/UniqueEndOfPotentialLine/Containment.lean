import TFNP.Results.Containments

/-! # UniqueEndOfPotentialLine is in EOPL by forgetting the extra violations -/

namespace TFNP

theorem uniqueEndOfPotentialLine_inEOPL : InEOPL uniqueEndOfPotentialLine :=
  ⟨uniqueEndOfPotentialLineToEndOfPotentialLineReduction⟩

end TFNP
