import TFNP.Reductions.GraphicalGameToBrouwer.Certificates
import PTime.TM.Pair

/-! # Compose the Brouwer circuit, its bounded weights, and its mesh parameters -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit PTime PTime.Encoding PTime.TM

def mapProgram (input : Rational × Game) : Brouwer.Instance :=
  let c := updateCircuit (inputGame input)
  finishMap ⟨input, ⟨c, boundedWeights c⟩⟩

noncomputable def mapCertificate :
    @Certificate (Rational × Game) (fun _ => Brouwer.Instance) mapInputEncoding
      (fun _ => Brouwer.Instance.binaryEncoding) mapProgram := by
  have circuit := updateCircuit_tm_certificate.comp inputGame_tm_certificate
  have weights := boundedWeightsCertificate.comp circuit
  let computed : @Certificate (Rational × Game) (fun _ => WeightedCircuit) mapInputEncoding
      (fun _ => weightedCircuitEncoding) (fun input =>
        ⟨updateCircuit (inputGame input), boundedWeights (updateCircuit (inputGame input))⟩) :=
    circuit.pairConstructor weights (by intro x y; rfl)
  let parts : @Certificate (Rational × Game) (fun _ => MapData) mapInputEncoding
      (fun _ => mapDataEncoding) (fun input =>
        ⟨input, ⟨updateCircuit (inputGame input), boundedWeights (updateCircuit (inputGame input))⟩⟩) :=
    (Certificate.identity mapInputEncoding).pairConstructor computed (by intro x y; rfl)
  exact finishMap_tm_certificate.comp parts

end TFNP.GraphicalGameToBrouwer
