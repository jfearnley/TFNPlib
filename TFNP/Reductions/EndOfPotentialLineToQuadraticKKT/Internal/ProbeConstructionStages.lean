import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaEvaluationStages
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeAddressCertificate

/-! # Construct the address and Boolean gates for a shifted mesa probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanCircuit LinearFixpoint StaircaseSmoothing

abbrev ProbeInput := ((MesaOracle × NandNetlist) × Nat) × Nat

def prepareProbe (input : ProbeInput) : List AffineGate × MesaEvaluationInput :=
  let oracle := input.1.1.1
  let circuit := input.1.1.2
  let probe := input.1.2
  let base := input.2
  let count := powerFor (2, oracle.addressWidth)
  let x := probeAddressGates 0 base count oracle.xOdd probe oracle.addressWidth
  let yBase := base + x.length
  let y := probeAddressGates 1 yBase count oracle.yOdd probe oracle.addressWidth
  let inputs := probeAddressWires oracle.addressWidth base ++
    probeAddressWires oracle.addressWidth yBase
  let start := yBase + y.length
  let boolean := circuit.gates.map (embedNandGate inputs start)
  let args := (((oracle, start + boolean.length), (4,2,3)),
    circuit.outputs.map (nandWireAddress inputs start))
  (x ++ y ++ boolean, args)

def probePrefix (input : List AffineGate × MesaEvaluationInput) : List AffineGate :=
  input.1

def probeEvaluationInput (input : List AffineGate × MesaEvaluationInput) : MesaEvaluationInput :=
  input.2

def closeProbe (input : List AffineGate × ClippedBlock) : ClippedBlock :=
  ⟨input.1 ++ input.2.gates, input.2.next, input.2.output⟩

theorem probeBlock_eq_stages (input : ProbeInput) :
    probeBlock input.1.1.1 input.1.1.2 input.1.2 input.2 =
      let prepared := prepareProbe input
      let args := prepared.2
      closeProbe (prepared.1, evaluateMesaBlock args.1.1.1 args.1.1.2 args.1.2 args.2) := rfl

ptime_encoding probeInputEncoding : ProbeInput
ptime_encoding preparedProbeEncoding : List AffineGate × MesaEvaluationInput
ptime_encoding closeProbeInputEncoding : List AffineGate × ClippedBlock

set_option maxRecDepth 12000

ptime_compile_compact prepareProbe
ptime_compile_compact probePrefix
ptime_compile_compact probeEvaluationInput
ptime_compile_compact closeProbe

end TFNP.QuadraticKKT.Backpropagation
