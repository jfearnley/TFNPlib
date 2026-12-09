import TFNP.Results.PPAD.PureCircuit.Containment
import TFNP.Reductions.StrongSpernerToPureCircuit

/-! # Strong Sperner is in PPAD -/

namespace TFNP

theorem strongSperner_inPPAD : InPPAD strongSperner :=
  pureCircuit_inPPAD.elim fun r => ⟨r.comp strongSpernerToPureCircuitReduction⟩

end TFNP
