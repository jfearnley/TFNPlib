import TFNP.Reductions.LeafToTwoDimensionalTucker.LabelProgram

/-! # Open compilation of the Leaf grid's labeling program -/

namespace TFNP.LeafToTwoDimensionalTucker

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_open_compile labelBits as leafSquareLabel

end TFNP.LeafToTwoDimensionalTucker
