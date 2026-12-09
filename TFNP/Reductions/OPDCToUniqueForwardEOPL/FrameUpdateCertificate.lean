import TFNP.Reductions.OPDCToUniqueForwardEOPL.CompactAdvance
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ReplayCertificate

/-! # Compile completion of one scheduled OPDC frame -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile updateFrame as updateOPDCFrame
ptime_compile resumeCompact as resumeOPDCFrame

end TFNP.OPDC.SliceWalk
