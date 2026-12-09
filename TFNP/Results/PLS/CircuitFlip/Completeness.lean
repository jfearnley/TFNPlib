import TFNP.Results.PLS.CircuitFlip.Containment
import TFNP.Results.PLS.CircuitFlip.Hardness

/-! # CircuitFlip is PLS-complete -/

namespace TFNP

theorem circuitFlip_plsComplete : PLSComplete circuitFlip := ⟨circuitFlip_inPLS, circuitFlip_plsHard⟩

end TFNP
