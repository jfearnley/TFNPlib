import TFNP.Reductions.OPDCToUniqueForwardEOPL.Recovery

/-! # Encoding the answer after the OPDC query has been resolved -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

ptime_encoding recoveryStageEncoding : Instance × Except Answer FrontierStep
ptime_compile_compact finishRecovery as finishOPDCRecovery

end TFNP.OPDC.SliceWalk
