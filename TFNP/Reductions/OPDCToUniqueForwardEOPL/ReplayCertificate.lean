import TFNP.Reductions.OPDCToUniqueForwardEOPL.IndexedReplay
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ReadCoordinateCertificate

/-! # Certify history replay separately from using its result -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile readReplayCode as readOPDCReplayCode

end TFNP.OPDC.SliceWalk
