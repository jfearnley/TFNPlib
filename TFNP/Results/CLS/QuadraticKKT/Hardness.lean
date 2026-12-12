import TFNP.Problems.QuadraticKKT.Verifier
import TFNP.Results.CLS.EndOfPotentialLine.Hardness
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT

/-! # Exact quadratic KKT on a box is CLS-hard -/

namespace TFNP

theorem quadraticKKT_clsHard : CLSHard quadraticKKT :=
  HardFor.of_reduction endOfPotentialLine_clsHard ⟨endOfPotentialLineToQuadraticKKTReduction⟩

end TFNP
