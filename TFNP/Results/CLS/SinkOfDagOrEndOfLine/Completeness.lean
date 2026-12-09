import TFNP.Results.CLS.SinkOfDagOrEndOfLine.Containment
import TFNP.Results.CLS.SinkOfDagOrEndOfLine.Hardness

/-! # CLS-completeness of SinkOfDag-or-EndOfLine -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_clsComplete : CLSComplete sinkOfDagOrEndOfLine :=
  ⟨sinkOfDagOrEndOfLine_inCLS,sinkOfDagOrEndOfLine_clsHard⟩

end TFNP
