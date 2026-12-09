import TFNP.Classes.PPA
import TFNP.Reductions.EndOfLineToLeaf

/-! # EndOfLine is in PPA via undirected edge subdivision -/

namespace TFNP

theorem endOfLine_inPPA : InPPA endOfLine :=
  ⟨endOfLineToLeafReduction⟩

end TFNP
