import TFNP.Classes.PPAD
import TFNP.Classes.PPADS
import TFNP.Reductions.EndOfLineToSinkOfLine

/-! # EndOfLine is in PPADS, and PPAD is contained in PPADS -/

namespace TFNP

theorem endOfLine_inPPADS : InPPADS endOfLine :=
  ⟨endOfLineToSinkOfLineReduction⟩

theorem ppad_subset_ppads : PPAD ⊆ PPADS :=
  GeneratedBy.subset_iff.mpr endOfLine_inPPADS

end TFNP
