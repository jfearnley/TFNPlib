import TFNP.Results.PPAD.PureCircuit.Containment
import TFNP.Results.PPAD.PureCircuit.Hardness

/-! # PPAD-completeness of Pure-Circuit -/

namespace TFNP

theorem pureCircuit_ppadComplete :
    PPADComplete pureCircuit :=
  ⟨pureCircuit_inPPAD,pureCircuit_ppadHard⟩

end TFNP
