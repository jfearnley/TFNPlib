import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierLine
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ReadCoordinateCertificate

/-! # Polynomial-time recognition of a valid OPDC query history -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile frontierValid as validateOPDCFrontier

end TFNP.OPDC.SliceWalk
