import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrameUpdateCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeSelection

/-! # Recover the result of the selected OPDC frame -/

namespace TFNP.OPDC.SliceWalk

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding resumeSelectionInputEncoding : Instance × FrontierScan
ptime_encoding resumeIndexFrameEncoding : (Instance × FrontierScan) × Nat
ptime_encoding resumedCompactEncoding : CompactResult
ptime_compile finishScannedResume as finishOPDCResume

end TFNP.OPDC.SliceWalk
