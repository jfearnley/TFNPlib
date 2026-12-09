import TFNP.Reductions.OPDCToUniqueForwardEOPL.Frontier

/-! # Polynomial-time reading of a bounded OPDC query coordinate -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile readCoordinateCode as readOPDCCoordinateCode

end TFNP.OPDC.SliceWalk
