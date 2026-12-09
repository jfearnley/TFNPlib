import TFNP.Results.PPAD.PureCircuit.Hardness
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit

/-! # Restricted Pure-Circuit is PPAD-hard -/

namespace TFNP

theorem restrictedPureCircuit_ppadHard : PPADHard restrictedPureCircuit :=
  pureCircuit_ppadHard.elim fun r => ⟨pureCircuitToRestrictedPureCircuitReduction.comp r⟩

end TFNP
