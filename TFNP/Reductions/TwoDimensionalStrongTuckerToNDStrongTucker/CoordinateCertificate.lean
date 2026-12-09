import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldProgram

/-! # Decode coordinates without constructing a label trace -/

namespace TFNP.StrongTuckerFolding

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile restoreTraceCoordinate as restoreFoldedCoordinate

end TFNP.StrongTuckerFolding
