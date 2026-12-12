import TFNP.Classes.PPAD
import TFNP.Reductions.EndOfLineToDiscreteBrouwer2D

/-! # Two-dimensional discrete Brouwer is PPAD-hard -/

namespace TFNP

theorem discreteBrouwer2D_ppadHard : PPADHard discreteBrouwer2D :=
  ⟨endOfLineToDiscreteBrouwer2DReduction⟩

end TFNP
