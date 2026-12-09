import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkPrograms

/-! # Certify the ranked network's successor and predecessor programs -/

namespace TFNP.PathCompression

ptime_compile matchNextNat as matchNextNat
ptime_compile matchPrevNat as matchPrevNat
ptime_compile dagNextNat as dagNextNat
ptime_compile compressionNext as compressionNext
ptime_compile compressionPrev as compressionPrev
ptime_compile dagNetworkNext as dagNetworkNext
ptime_compile dagNetworkPrev as dagNetworkPrev
ptime_compile mirroredNext as mirroredNext
ptime_compile mirroredPrev as mirroredPrev

end TFNP.PathCompression
