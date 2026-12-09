import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierWires

/-! # Shared decoding of the vertices in an OPDC recovery witness -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile_compact decodeVertex as decodeOPDCVertex

end TFNP.OPDC.SliceWalk
