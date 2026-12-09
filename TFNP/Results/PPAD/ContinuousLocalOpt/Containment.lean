import TFNP.Classes.CLS
import TFNP.Classes.PPAD
import TFNP.Reductions.ContinuousLocalOptToEndOfLine

/-! # Continuous local optimization is in PPAD via the oriented Kuhn grid -/

namespace TFNP

theorem continuousLocalOpt_inPPAD : InPPAD continuousLocalOpt :=
  ⟨continuousLocalOptToEndOfLineReduction⟩

end TFNP
