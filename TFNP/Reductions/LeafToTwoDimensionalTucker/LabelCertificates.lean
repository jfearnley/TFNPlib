import TFNP.Reductions.LeafToTwoDimensionalTucker.LabelOpen

/-! # Polynomial-time programs for the Leaf square -/

namespace TFNP.LeafToTwoDimensionalTucker

set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- The synthesis and recovery adapters use the generated boundary encodings.
ptime_compile labelBits as leafSquareLabel
ptime_compile squareInputs as leafSquareInputs
ptime_compile squareOutputs as leafSquareOutputs
ptime_compile attachSquare as attachLeafSquare
ptime_compile recover as leafFromTucker

abbrev leafSquareLabelInputEncoding := leafSquareLabel_graph.inputBoundary.field0.encoding
abbrev leafFromTuckerInputEncoding := leafFromTucker_graph.inputBoundary.field0.encoding

end TFNP.LeafToTwoDimensionalTucker
