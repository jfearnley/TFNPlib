import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassRecoveryCertificate

/-! # Composed certificate for stage-one recovery -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

theorem stageOneRecovery_certified :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x => recoverStageOneBounded (stageOneTolerance ((stageOneGame x.1).actionCount 0)) x.1 x.2) :=
  twoPassRecovery_certified .eight stageOneTolerance_tm_certificate stageOneGrid_tm_certificate

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
