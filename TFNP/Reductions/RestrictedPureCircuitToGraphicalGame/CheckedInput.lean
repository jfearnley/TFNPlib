import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Construction

/-! # Send an invalid source instance to the empty circuit before building the game -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

def checkedInput (input : Gadgets × RestrictedPureCircuit.Instance) : Gadgets × RestrictedPureCircuit.Instance :=
  if input.2.valid then input else (input.1, ⟨⟨[], []⟩, []⟩)

set_option maxRecDepth 10000 in
ptime_compile_compact checkedInput

end TFNP.RestrictedPureCircuitToGraphicalGame
