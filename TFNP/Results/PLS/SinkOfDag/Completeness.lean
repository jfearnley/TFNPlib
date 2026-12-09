import TFNP.Results.PLS.SinkOfDag.Containment
import TFNP.Results.PLS.SinkOfDag.Hardness

/-! # PLS-completeness of SinkOfDag -/

namespace TFNP

theorem sinkOfDag_plsComplete : PLSComplete sinkOfDag :=
  ⟨sinkOfDag_inPLS, sinkOfDag_plsHard⟩

end TFNP
