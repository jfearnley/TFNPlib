import TFNP.Classes.PLS
import TFNP.Reductions.SinkOfDagToLocalOpt

/-! # SinkOfDag is in PLS via a local search for a witnessed sink -/

namespace TFNP

theorem sinkOfDag_inPLS : InPLS sinkOfDag :=
  ⟨sinkOfDagToLocalOptReduction⟩

end TFNP
