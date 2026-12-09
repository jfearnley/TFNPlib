import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueryCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses

/-! # Certify the fixed-width stencil query used by the arithmetic probes -/

namespace TFNP.MeteredSubdivision

ptime_encoding staircaseProbeInputEncoding : EndOfPotentialLine.Instance × Bits

ptime_compile_compact [
  queryTrack as queryTrack,
  queryNorthwest as queryNorthwest,
  queryWidened as queryWidened,
  queryPicture as queryPicture,
  queryColor as queryColor,
  queryStencilColors as queryStencilColors,
  fromProbeBits as fromProbeBits,
  staircaseProbeAxes as staircaseProbeAxes,
  runStaircaseProbe as runStaircaseProbe
]

end TFNP.MeteredSubdivision
