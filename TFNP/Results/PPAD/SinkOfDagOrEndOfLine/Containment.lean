import TFNP.Classes.PPAD
import TFNP.Problems.SinkOfDagOrEndOfLine

/-! # Solve the EndOfLine component to obtain a PPAD containment -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_inPPAD : InPPAD sinkOfDagOrEndOfLine :=
  ⟨EitherSolution.toRight SinkOfDag.problem EndOfLine.problem⟩

end TFNP
