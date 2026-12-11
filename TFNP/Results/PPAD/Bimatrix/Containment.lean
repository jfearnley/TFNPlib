import TFNP.Problems.Bimatrix.Verifier
import TFNP.Reductions.BimatrixToLinearFixpoint
import TFNP.Results.PPAD.LinearFixpoint.Containment

/-! # Exact rational bimatrix equilibrium is in PPAD via LinearFixpoint -/

namespace TFNP

theorem bimatrix_inPPAD : InPPAD bimatrix :=
  GeneratedBy.of_reduction linearFixpoint_inPPAD ⟨bimatrixToLinearFixpointReduction⟩

end TFNP
