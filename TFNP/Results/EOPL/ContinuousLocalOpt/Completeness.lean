import TFNP.Results.EOPL.ContinuousLocalOpt.Containment
import TFNP.Results.EOPL.ContinuousLocalOpt.Hardness

/-! # EOPL-completeness of ContinuousLocalOpt -/

namespace TFNP

theorem continuousLocalOpt_eoplComplete : EOPLComplete continuousLocalOpt :=
  ⟨continuousLocalOpt_inEOPL,continuousLocalOpt_eoplHard⟩

end TFNP
