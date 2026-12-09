import TFNP.Results.Containments
import TFNP.Results.EitherSolution

/-! # SinkOfDag-or-EndOfLine is EOPL-hard -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_eoplHard : EOPLHard sinkOfDagOrEndOfLine := by
  change (endOfPotentialLine : FNPProblem) ∈ GeneratedBy sinkOfDagOrEndOfLine
  rw [sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
  exact eopl_subset_ppad_inter_pls (searchReduction_refl endOfPotentialLine)

end TFNP
