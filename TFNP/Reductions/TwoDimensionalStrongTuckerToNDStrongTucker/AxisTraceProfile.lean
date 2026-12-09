import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldProgram

/-! # Source model for the fold that traces one Tucker axis -/

namespace TFNP.StrongTuckerFolding

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_source_fold_profile runAxisTrace for runFoldedAxisTrace at recordAxisTrace as axisTraceFold

end TFNP.StrongTuckerFolding
