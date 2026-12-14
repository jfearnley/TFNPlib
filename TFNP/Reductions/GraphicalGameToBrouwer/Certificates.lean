import TFNP.Data.GraphicalGame.ScoreCertificate
import TFNP.Data.Circuit.RationalTrace.BoundedWeightCertificate
import TFNP.Reductions.GraphicalGameToBrouwer.Rounding

/-! # PTime compilation of the Brouwer map and probability recovery -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit PTime PTime.Encoding PTime.TM

ptime_encoding mapInputEncoding : Rational × Game

def inputGame (input : Rational × Game) : Game := input.2

ptime_compile_compact inputGame

set_option maxRecDepth 10000 in
ptime_compile_compact updateCircuit as updateCircuit

abbrev WeightedCircuit := Circuit × List Nat
abbrev MapData := (Rational × Game) × WeightedCircuit

ptime_encoding weightedCircuitEncoding : WeightedCircuit
ptime_encoding mapDataEncoding : MapData

def finishMap (data : MapData) : Brouwer.Instance :=
  let (ε, g) := data.1
  let bound := lipschitz g
  let step := precision ε g
  ⟨data.2.1, data.2.2, (bound + 2) * step, ⟨1, step⟩, bound⟩

set_option maxRecDepth 10000 in
ptime_compile_compact finishMap

set_option maxRecDepth 10000 in
ptime_compile_compact recover as recover

end TFNP.GraphicalGameToBrouwer
