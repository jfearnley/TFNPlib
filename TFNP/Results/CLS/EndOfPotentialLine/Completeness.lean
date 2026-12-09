import TFNP.Results.CLS.EndOfPotentialLine.Containment
import TFNP.Results.CLS.EndOfPotentialLine.Hardness

/-! # CLS-completeness of EndOfPotentialLine -/

namespace TFNP

theorem endOfPotentialLine_clsComplete : CLSComplete endOfPotentialLine :=
  ⟨endOfPotentialLine_inCLS,endOfPotentialLine_clsHard⟩

end TFNP
