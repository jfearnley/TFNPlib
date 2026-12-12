import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.StageThreeArithmeticCertificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.ArithmeticCertificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.BoundedRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Certificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.RecoveryCertificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TwoPassBimatrixCertificate

/-! # PTime certificates for the sparse win–lose instance and recovery maps -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open PTime.Encoding PTime.TM Polymatrix
open DualColumnSimulation (maxActions maxActions_tm_certificate)

theorem simulatePlayer_certified (side : Bool) :
    Certified Game.binaryEncoding Game.binaryEncoding (simulatePlayer side) :=
  TwoPassBimatrixCertificate.orientationCertified simulatePlayer_tm_certificate side

theorem winLoseGame_certified : Certified Game.binaryEncoding Game.binaryEncoding winLoseGame := by
  obtain ⟨first⟩ := simulatePlayer_certified false
  obtain ⟨second⟩ := simulatePlayer_certified true
  exact ⟨second.comp first⟩

set_option maxHeartbeats 3000000 in
theorem winLoseRecovery_certified :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x => recoverWinLoseBounded (winLoseTolerance (maxActions (winLoseGame x.1))) x.1 x.2) :=
  TwoPassBimatrixCertificate.twoPassRoundedCertified (simulate := simulatePlayer) (recover := recoverPlayer)
    (size := maxActions) (tolerance := winLoseTolerance) (grid := winLoseGrid)
    simulatePlayer_certified recoverPlayer_tm_certificate maxActions_tm_certificate
    winLoseTolerance_tm_certificate winLoseGrid_tm_certificate

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
