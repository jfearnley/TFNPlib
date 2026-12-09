import TFNP.Results.CLS.EndOfPotentialLine.Containment
import TFNP.Classes.EOPL

/-! # EOPL-hardness of ContinuousLocalOpt -/

namespace TFNP

theorem continuousLocalOpt_eoplHard : EOPLHard continuousLocalOpt :=
  endOfPotentialLine_inCLS

end TFNP
