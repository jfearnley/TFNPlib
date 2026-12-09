import TFNP.Classes.PPAD
import TFNP.Reductions.EndOfLineToStrongSperner

/-! # Strong Sperner is PPAD-hard -/

namespace TFNP

theorem strongSperner_ppadHard : PPADHard strongSperner :=
  ⟨endOfLineToStrongSpernerReduction⟩

end TFNP
