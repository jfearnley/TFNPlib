import TFNP.Problems.EitherSolution
import TFNP.Problems.EndOfLine
import TFNP.Problems.SinkOfDag

/-!
# SinkOfDag or EndOfLine

The instance is one instance of each problem, and either answer suffices.
This is the concrete common problem used by Göös et al. in
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP

def sinkOfDagOrEndOfLine : TFNPProblem :=
  EitherSolution.anchor sinkOfDag endOfLine

end TFNP
