import TFNP.Results.PPAD.StrongSperner.Hardness
import TFNP.Reductions.StrongSpernerToPureCircuit

/-! # Pure-Circuit is PPAD-hard -/

namespace TFNP

theorem pureCircuit_ppadHard : PPADHard pureCircuit :=
  strongSperner_ppadHard.elim fun r => ⟨strongSpernerToPureCircuitReduction.comp r⟩

end TFNP
