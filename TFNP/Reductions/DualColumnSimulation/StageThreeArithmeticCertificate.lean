import TFNP.Reductions.DualColumnSimulation.StageThreeArithmetic

/-! # PTime certificates for the stage-three tolerance, grid, and size -/

namespace TFNP.DualColumnSimulation

open Polymatrix

ptime_compile_compact maxActions as maxActions
ptime_compile_compact stageThreeTolerance as stageThreeTolerance
ptime_compile_compact stageThreeData as stageThreeData
ptime_compile_compact stageThreeGrid as stageThreeGrid

end TFNP.DualColumnSimulation
