import TFNP.Problems.LinearFixpoint
import TFNP.Reductions.LinearFixpointToBrouwer
import TFNP.Results.PPAD.Brouwer.Containment

/-! # Exact rational piecewise-linear fixed points are in PPAD via Brouwer -/

namespace TFNP

theorem linearFixpoint_inPPAD : InPPAD linearFixpoint :=
  GeneratedBy.of_reduction brouwer_inPPAD ⟨linearFixpointToBrouwerReduction⟩

end TFNP
