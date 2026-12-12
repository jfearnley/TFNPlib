import TFNP.Results.Collapse
import TFNP.Results.PPAD.QuadraticKKT.Containment
import TFNP.Results.PLS.QuadraticKKT.Containment

/-! # Exact quadratic KKT on a box is in CLS -/

namespace TFNP

theorem quadraticKKT_inCLS : InCLS quadraticKKT := by
  change quadraticKKT ∈ CLS
  rw [cls_eq_ppad_inter_pls]
  exact ⟨quadraticKKT_inPPAD, quadraticKKT_inPLS⟩

end TFNP
