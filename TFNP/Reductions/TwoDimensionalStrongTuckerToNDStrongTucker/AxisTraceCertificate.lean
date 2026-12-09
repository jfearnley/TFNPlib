import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.AxisTraceCapacity

/-! # Polynomial-time tracing of an individual folded axis -/

namespace TFNP.StrongTuckerFolding

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding axisTraceInputEncoding : AxisTraceInput
ptime_encoding axisTraceEncoding : AxisTrace
ptime_compile runAxisTrace as runFoldedAxisTrace

end TFNP.StrongTuckerFolding
