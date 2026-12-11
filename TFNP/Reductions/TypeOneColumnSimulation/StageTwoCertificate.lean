import TFNP.Reductions.TypeOneColumnSimulation.StageOneCertificate
import TFNP.Reductions.TypeOneColumnSimulation.StageTwoConstruction

/-! # PTime certificate for the two level-four passes -/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix

theorem stageTwoGame_certified :
    Certified Game.binaryEncoding Game.binaryEncoding stageTwoGame := by
  obtain ⟨first⟩ := simulatePlayer_certified .four false
  obtain ⟨second⟩ := simulatePlayer_certified .four true
  exact ⟨second.comp first⟩

end TFNP.TypeOneColumnSimulation
