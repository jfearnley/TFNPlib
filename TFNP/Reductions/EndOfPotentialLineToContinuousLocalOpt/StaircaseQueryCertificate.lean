import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueryProgram

/-! # PTime certificates for addressing and traversing the metered graph -/

namespace TFNP.MeteredSubdivision

ptime_compile queryAddress as queryAddress
ptime_compile queryDecode as queryDecode
ptime_compile queryNext as queryNext
ptime_compile queryPrevious as queryPrevious
ptime_compile queryEast as queryEast
ptime_compile queryNorth as queryNorth

end TFNP.MeteredSubdivision
