import TFNP.Reductions.QuadraticKKTToLocalOpt.Grid

/-! # PTime programs for the grid, coordinate moves, and unsigned costs -/

namespace TFNP.QuadraticKKT.GridSearch

open PTime.Encoding

ptime_encoding gridVertexEncoding : Grid × Bits
ptime_compile_compact makeGrid as prepareGrid
ptime_compile_compact Grid.next as moveGridVertex
ptime_compile_compact Grid.costBits as readGridCost
ptime_compile Grid.axes as gridAxes
ptime_compile Grid.costWidth as gridCostWidth

end TFNP.QuadraticKKT.GridSearch
