import TFNP.Data.Polymatrix.NashConversion.Executable

/-! # PTime certificates for converting Nash equilibria to well-supported equilibria -/

namespace TFNP.Polymatrix.NashConversion

ptime_compile bestAction as bestAction
ptime_compile reallocateRow as reallocateRow
ptime_compile actionScores as actionScores
ptime_compile convertProfile as convertProfile

end TFNP.Polymatrix.NashConversion
