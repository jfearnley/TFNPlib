import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldProgram

/-! # Compile the binary-width fold schedule independently of the query point -/

namespace TFNP.StrongTuckerFolding

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile squarePlan as foldedTuckerPlan

end TFNP.StrongTuckerFolding
