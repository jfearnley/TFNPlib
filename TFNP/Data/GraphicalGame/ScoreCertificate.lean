import TFNP.Data.GraphicalGame.ScoreBank

/-! # Certified construction of graphical-game payoff circuits -/

namespace TFNP.GraphicalGame

set_option maxRecDepth 12000

ptime_compile PayoffTable.gateCount as gateCount
ptime_compile PayoffTable.scoreGates as scoreGates
ptime_compile bank as bank
ptime_compile scoreCircuit as scoreCircuit

end TFNP.GraphicalGame
