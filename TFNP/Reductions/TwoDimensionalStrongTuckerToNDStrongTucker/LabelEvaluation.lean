import TFNP.Data.Circuit.BooleanBounds
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.LabelStages

/-! # Evaluate the base circuit and restore the folded-axis signs -/

namespace TFNP.StrongTuckerFolding

abbrev LabelTraceInput := BooleanCircuit × Bits × AxisTracePair

def evaluateLabelTrace (input : LabelTraceInput) : Bits :=
  let (circuit, coordinates, x, y) := input
  replayDecorations (circuit.eval coordinates) (x.2 ++ y.2)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding labelTraceInputEncoding : LabelTraceInput
ptime_compile evaluateLabelTrace

end TFNP.StrongTuckerFolding
