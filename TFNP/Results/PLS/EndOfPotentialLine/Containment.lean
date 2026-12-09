import TFNP.Classes.PLS
import TFNP.Reductions.EndOfPotentialLineToLocalOpt

/-! # EndOfPotentialLine is in PLS via its complemented potential -/

namespace TFNP

theorem endOfPotentialLine_inPLS : InPLS endOfPotentialLine :=
  ⟨endOfPotentialLineToLocalOptReduction⟩

end TFNP
