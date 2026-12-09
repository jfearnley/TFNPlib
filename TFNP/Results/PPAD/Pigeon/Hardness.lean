import TFNP.Classes.PPAD
import TFNP.Reductions.EndOfLineToPigeon

/-! # Pigeon is PPAD-hard via EndOfLine -/

namespace TFNP

theorem pigeon_ppadHard : PPADHard Pigeon.problem :=
  ⟨endOfLineToPigeonReduction⟩

end TFNP
