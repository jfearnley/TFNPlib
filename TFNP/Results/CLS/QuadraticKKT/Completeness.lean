import TFNP.Results.CLS.QuadraticKKT.Containment
import TFNP.Results.CLS.QuadraticKKT.Hardness

/-!
# CLS-completeness of exact quadratic KKT on a box

Membership follows from the PPAD and PLS reductions. Hardness follows
from EndOfPotentialLine.
-/

namespace TFNP

theorem quadraticKKT_clsComplete : CLSComplete quadraticKKT :=
  ⟨quadraticKKT_inCLS,quadraticKKT_clsHard⟩

end TFNP
