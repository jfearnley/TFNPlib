import TFNP.Results.EOPL.SinkOfDagOrEndOfLine.Containment
import TFNP.Results.EOPL.SinkOfDagOrEndOfLine.Hardness

/-! # EOPL-completeness of SinkOfDag-or-EndOfLine -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_eoplComplete : EOPLComplete sinkOfDagOrEndOfLine :=
  ⟨sinkOfDagOrEndOfLine_inEOPL,sinkOfDagOrEndOfLine_eoplHard⟩

end TFNP
