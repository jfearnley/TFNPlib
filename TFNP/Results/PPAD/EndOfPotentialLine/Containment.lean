import TFNP.Results.Containments

/-! # EndOfPotentialLine is in PPAD via its underlying line instance -/

namespace TFNP

theorem endOfPotentialLine_inPPAD : InPPAD endOfPotentialLine :=
  ⟨endOfPotentialLineToEndOfLineReduction⟩

end TFNP
