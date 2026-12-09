import TFNP.Classes.PLS
import TFNP.Reductions.CircuitFlipToLocalOpt

/-! # CircuitFlip is in PLS via LocalOpt -/

namespace TFNP

theorem circuitFlip_inPLS : InPLS circuitFlip := ⟨circuitFlipToLocalOptReduction⟩

end TFNP
