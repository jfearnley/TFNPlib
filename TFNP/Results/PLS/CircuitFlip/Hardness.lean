import TFNP.Classes.PLS
import TFNP.Reductions.LocalOptToCircuitFlip

/-! # CircuitFlip is PLS-hard via LocalOpt -/

namespace TFNP

theorem circuitFlip_plsHard : PLSHard circuitFlip := ⟨localOptToCircuitFlipReduction⟩

end TFNP
