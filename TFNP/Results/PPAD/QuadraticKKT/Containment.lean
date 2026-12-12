import TFNP.Reductions.QuadraticKKTToLinearFixpoint
import TFNP.Results.PPAD.LinearFixpoint.Containment

/-! # Exact quadratic KKT on a box is in PPAD -/

namespace TFNP

theorem quadraticKKT_inPPAD : InPPAD quadraticKKT :=
  GeneratedBy.of_reduction linearFixpoint_inPPAD ⟨quadraticKKTToLinearFixpointReduction⟩

end TFNP
