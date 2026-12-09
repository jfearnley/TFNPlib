import TFNP.Results.CLS.ContinuousLocalOpt.Containment
import TFNP.Results.CLS.ContinuousLocalOpt.Hardness

/-! # CLS-completeness of its defining problem -/

namespace TFNP

theorem continuousLocalOpt_clsComplete : CLSComplete continuousLocalOpt :=
  ⟨continuousLocalOpt_inCLS, continuousLocalOpt_clsHard⟩

end TFNP
