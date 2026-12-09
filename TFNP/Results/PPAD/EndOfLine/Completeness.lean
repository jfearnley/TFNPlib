import TFNP.Results.PPAD.EndOfLine.Containment
import TFNP.Results.PPAD.EndOfLine.Hardness

/-! # PPAD-completeness of EndOfLine -/

namespace TFNP

theorem endOfLine_ppadComplete : PPADComplete endOfLine :=
  ⟨endOfLine_inPPAD, endOfLine_ppadHard⟩

end TFNP
