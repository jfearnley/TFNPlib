import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierScan
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ReadCoordinateCertificate

/-! # Inspect the source fold for the OPDC history scan -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_source_fold_profile scanFrontier for scanOPDCFrontier at scanFrame as frontierScanFold

end TFNP.OPDC.SliceWalk
