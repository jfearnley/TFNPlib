import TFNP.Classes.PPP
import TFNP.Reductions.EndOfLineToPigeon

/-! # EndOfLine is in PPP via the redirecting pigeonhole circuit -/

namespace TFNP

theorem endOfLine_inPPP : InPPP endOfLine :=
  ⟨endOfLineToPigeonReduction⟩

end TFNP
