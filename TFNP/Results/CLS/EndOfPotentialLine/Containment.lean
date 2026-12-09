import TFNP.Classes.CLS
import TFNP.Classes.EOPL
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt

/-! # EndOfPotentialLine is in CLS via the continuous staircase -/

namespace TFNP

theorem endOfPotentialLine_inCLS : InCLS endOfPotentialLine :=
  ⟨endOfPotentialLineToContinuousLocalOptReduction⟩

theorem eopl_subset_cls : EOPL ⊆ CLS :=
  GeneratedBy.subset_iff.mpr endOfPotentialLine_inCLS

end TFNP
