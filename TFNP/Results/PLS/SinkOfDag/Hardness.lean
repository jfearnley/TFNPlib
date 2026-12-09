import TFNP.Classes.PLS
import TFNP.Reductions.LocalOptToSinkOfDag

/-! # SinkOfDag is PLS-hard by reversing the LocalOpt cost order -/

namespace TFNP

theorem sinkOfDag_plsHard : PLSHard sinkOfDag :=
  ⟨localOptToSinkOfDagReduction⟩

end TFNP
