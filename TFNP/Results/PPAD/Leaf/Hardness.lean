import TFNP.Classes.PPAD
import TFNP.Reductions.EndOfLineToLeaf

/-! # Leaf is PPAD-hard via EndOfLine -/

namespace TFNP

theorem leaf_ppadHard : PPADHard Leaf.problem :=
  ⟨endOfLineToLeafReduction⟩

end TFNP
