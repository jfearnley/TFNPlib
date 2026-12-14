import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Recovery

/-! # PTime compilation of the shared circuit recovery program -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

set_option maxRecDepth 10000 in
ptime_compile_compact decode as decode

set_option maxRecDepth 10000 in
ptime_compile_compact recover as recover

end TFNP.RestrictedPureCircuitToGraphicalGame
