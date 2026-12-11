import TFNP.Reductions.EndOfLineToSinkOfLine
import TFNP.Results.PPP.SinkOfLine.Containment

/-! # EndOfLine is in PPP via SinkOfLine -/

namespace TFNP

theorem endOfLine_inPPP : InPPP endOfLine :=
  sinkOfLine_inPPP.elim fun r => ⟨r.comp endOfLineToSinkOfLineReduction⟩

end TFNP
