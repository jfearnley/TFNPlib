import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneBoundedRecovery

/-! # Certified tolerance and grid calculations for stage one -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageOneData (g : Game) : BimatrixNash.Data :=
  ⟨g, stageOneTolerance (g.actionCount 0)⟩

def gameActionCount (g : Game) : Nat := g.actionCount 0

ptime_compile_compact stageOneData
ptime_compile_compact gameActionCount
ptime_compile_compact stageOneTolerance as stageOneTolerance
ptime_compile_compact intermediateTolerance as intermediateTolerance
ptime_compile_compact stageOneGrid as stageOneGrid

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
