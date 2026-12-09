import TFNP.Results.PLS.LocalOpt.Containment
import TFNP.Results.PLS.LocalOpt.Hardness

/-! # PLS-completeness of LocalOpt -/

namespace TFNP

theorem localOpt_plsComplete : PLSComplete localOpt :=
  ⟨localOpt_inPLS, localOpt_plsHard⟩

end TFNP
