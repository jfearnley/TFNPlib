import TFNP.Classes.CLS
import TFNP.Classes.PLS
import TFNP.Reductions.ContinuousLocalOptToLocalOpt

/-! # Continuous local optimization is in PLS via rounded local search -/

namespace TFNP

theorem continuousLocalOpt_inPLS : InPLS continuousLocalOpt :=
  ⟨continuousLocalOptToLocalOptReduction⟩

end TFNP
