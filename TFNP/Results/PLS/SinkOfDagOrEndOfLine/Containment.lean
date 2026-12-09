import TFNP.Problems.SinkOfDagOrEndOfLine
import TFNP.Results.PLS.SinkOfDag.Containment

/-! # Solve the SinkOfDag component to obtain a PLS containment -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_inPLS : InPLS sinkOfDagOrEndOfLine :=
  GeneratedBy.of_reduction sinkOfDag_inPLS ⟨EitherSolution.toLeft SinkOfDag.problem EndOfLine.problem⟩

end TFNP
