import TFNP.Reductions.QuadraticKKTToLocalOpt
import TFNP.Results.PLS.LocalOpt.Containment

/-! # Exact quadratic KKT on a box is in PLS -/

namespace TFNP

theorem quadraticKKT_inPLS : InPLS quadraticKKT :=
  GeneratedBy.of_reduction localOpt_inPLS ⟨quadraticKKTToLocalOptReduction⟩

end TFNP
