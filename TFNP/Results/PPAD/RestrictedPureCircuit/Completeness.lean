import TFNP.Results.PPAD.RestrictedPureCircuit.Containment
import TFNP.Results.PPAD.RestrictedPureCircuit.Hardness

/-! # PPAD-completeness of restricted Pure-Circuit -/

namespace TFNP

theorem restrictedPureCircuit_ppadComplete :
    PPADComplete restrictedPureCircuit :=
  ⟨restrictedPureCircuit_inPPAD,restrictedPureCircuit_ppadHard⟩

end TFNP
