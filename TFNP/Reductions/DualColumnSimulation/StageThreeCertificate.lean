import TFNP.Reductions.DualColumnSimulation.StageThreeArithmeticCertificate
import TFNP.Reductions.DualColumnSimulation.StageThreeBoundedRecovery
import TFNP.Reductions.DualColumnSimulation.Certificate
import TFNP.Reductions.DualColumnSimulation.RecoveryCertificate
import TFNP.Reductions.TwoPassBimatrixCertificate

/-! # PTime certificates for the stage-three instance and recovery maps -/

namespace TFNP.DualColumnSimulation

open PTime.Encoding PTime.TM Polymatrix

theorem simulatePlayer_certified (side : Bool) :
    Certified Game.binaryEncoding Game.binaryEncoding (simulatePlayer side) :=
  BimatrixCertificates.orientationCertified simulatePlayer_tm_certificate side

theorem stageThreeGame_certified : Certified Game.binaryEncoding Game.binaryEncoding stageThreeGame := by
  obtain ⟨first⟩ := simulatePlayer_certified false
  obtain ⟨second⟩ := simulatePlayer_certified true
  exact ⟨second.comp first⟩

set_option maxHeartbeats 3000000 in
theorem stageThreeRecovery_certified :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x => recoverStageThreeBounded (stageThreeTolerance (maxActions (stageThreeGame x.1))) x.1 x.2) :=
  BimatrixCertificates.twoPassRoundedCertified (simulate := simulatePlayer) (recover := recoverPlayer)
    (size := maxActions) (tolerance := stageThreeTolerance) (grid := stageThreeGrid)
    simulatePlayer_certified recoverPlayer_tm_certificate maxActions_tm_certificate
    stageThreeTolerance_tm_certificate stageThreeGrid_tm_certificate

end TFNP.DualColumnSimulation
