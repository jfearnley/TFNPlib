import TFNP.Reductions.RestrictedPureCircuitToRePolymatrix.Gadgets

/-! # PTime certificate for the integer payoff game construction -/

namespace TFNP.RestrictedPureCircuitToRePolymatrix

open RestrictedPolymatrixWSNE (GameData)

def buildData (x : RestrictedPureCircuit.Instance) : GameData :=
  if x.valid then ⟨buildGame x, x.colors⟩ else ⟨⟨[], []⟩, []⟩

ptime_compile buildGame as rePolymatrixGame
ptime_compile_compact buildData

end TFNP.RestrictedPureCircuitToRePolymatrix
