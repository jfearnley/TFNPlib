import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoBoundedRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassRecoveryCertificate

/-! # Certified tolerance, grid and recovery for stage two -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageTwoData (g : Game) : BimatrixNash.Data :=
  ⟨g, stageTwoTolerance (g.actionCount 0)⟩

ptime_compile_compact stageTwoData
ptime_compile_compact stageTwoTolerance as stageTwoTolerance
ptime_compile_compact stageTwoGrid as stageTwoGrid

theorem stageTwoRecovery_certified :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x => recoverStageTwoBounded (stageTwoTolerance ((stageTwoGame x.1).actionCount 0)) x.1 x.2) :=
  twoPassRecovery_certified .four stageTwoTolerance_tm_certificate stageTwoGrid_tm_certificate

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
