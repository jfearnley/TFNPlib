import TFNP.Reductions.OPDCToUniqueForwardEOPL.ScanCapacity

/-! # Compile the forward pass over an OPDC vertex's query histories -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding frontierInputEncoding : Instance × Frontier
ptime_compile scanFrontier as scanOPDCFrontier

end TFNP.OPDC.SliceWalk
