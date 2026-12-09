import TFNP.Results.CLS.EndOfPotentialLine.Containment
import TFNP.Results.EOPL.SinkOfDagOrEndOfLine.Containment

/-! # SinkOfDag-or-EndOfLine is in CLS -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_inCLS : InCLS sinkOfDagOrEndOfLine :=
  eopl_subset_cls sinkOfDagOrEndOfLine_inEOPL

end TFNP
