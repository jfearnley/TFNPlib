import TFNP.Results.PPAD.RestrictedPureCircuit.Containment
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit

/-! # Pure-Circuit is in PPAD -/

namespace TFNP

theorem pureCircuit_inPPAD : InPPAD pureCircuit :=
  restrictedPureCircuit_inPPAD.elim fun r => ⟨r.comp pureCircuitToRestrictedPureCircuitReduction⟩

end TFNP
