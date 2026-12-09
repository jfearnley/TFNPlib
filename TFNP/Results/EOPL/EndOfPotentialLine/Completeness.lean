import TFNP.Results.EOPL.EndOfPotentialLine.Containment
import TFNP.Results.EOPL.EndOfPotentialLine.Hardness

/-! # EOPL-completeness of EndOfPotentialLine -/

namespace TFNP

theorem endOfPotentialLine_eoplComplete : EOPLComplete endOfPotentialLine :=
  ⟨endOfPotentialLine_inEOPL, endOfPotentialLine_eoplHard⟩

end TFNP
