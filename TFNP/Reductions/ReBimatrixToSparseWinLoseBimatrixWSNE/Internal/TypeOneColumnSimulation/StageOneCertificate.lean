import TFNP.Core.ConstantCertificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Certificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneConstruction

/-! # Certificate for the two-pass stage-one instance map -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open PTime.Encoding PTime.TM Polymatrix

ptime_encoding simulationParametersEncoding : Level × Bool

ptime_encoding simulationEncoding : (Level × Bool) × Game

private def simulationInput : PairInput simulationParametersEncoding Game.binaryEncoding :=
  PairInput.ofCanonical simulationEncoding (by
    intro params g
    change constructor 0 (simulationParametersEncoding.encode params ++
      (Game.binaryEncoding.encode g ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

/-- Specialize the checked simulator to a fixed level and orientation. -/
theorem simulatePlayer_certified (level : Level) (columnPlayer : Bool) :
    Certified Game.binaryEncoding Game.binaryEncoding (simulatePlayer level columnPlayer) := by
  have raw : @Certificate ((Level × Bool) × Game) (fun _ => Game)
      simulationEncoding (fun _ => Game.binaryEncoding)
      (fun input => simulatePlayer input.1.1 input.1.2 input.2) :=
    simulatePlayer_tm_certificate
  let params := LinearFixpoint.constantCertificate Game.binaryEncoding
    simulationParametersEncoding (level, columnPlayer)
  exact ⟨(simulationInput.adapt raw).comp (PairCertificate.pair params (Certificate.identity Game.binaryEncoding))⟩

theorem stageOneGame_certified : Certified Game.binaryEncoding Game.binaryEncoding stageOneGame := by
  obtain ⟨first⟩ := simulatePlayer_certified .eight false
  obtain ⟨second⟩ := simulatePlayer_certified .eight true
  exact ⟨second.comp first⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
