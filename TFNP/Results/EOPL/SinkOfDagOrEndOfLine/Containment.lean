import TFNP.Classes.EOPL
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine

/-! # SinkOfDag-or-EndOfLine is in EOPL via the ranked network -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_inEOPL : InEOPL sinkOfDagOrEndOfLine :=
  ⟨sinkOfDagOrEndOfLineToEndOfPotentialLineReduction⟩

end TFNP
