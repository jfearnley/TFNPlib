import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Construction

/-! # Polynomial-time construction for a supplied fixed gadget family -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

ptime_encoding constructionInputEncoding : Gadgets × RestrictedPureCircuit.Instance

set_option maxRecDepth 10000 in
ptime_compile_compact build as build

end TFNP.RestrictedPureCircuitToGraphicalGame
