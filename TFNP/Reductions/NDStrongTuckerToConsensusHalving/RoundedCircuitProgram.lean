import TFNP.Data.Circuit.BooleanBounds
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedLabel

/-! # Polynomial-time programs for the rounded labeling circuit -/

namespace TFNP.NDStrongTucker

open PTime.Encoding

def labelAxes (x : Instance) : List Unit := x.bounds.map fun _ => ()

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding roundedLabelInputEncoding : Instance × Bits
ptime_compile sampleAxes as consensusSampleAxes
ptime_compile labelAxes as consensusLabelAxes
ptime_compile roundedLabel as consensusRoundedLabel

end TFNP.NDStrongTucker
