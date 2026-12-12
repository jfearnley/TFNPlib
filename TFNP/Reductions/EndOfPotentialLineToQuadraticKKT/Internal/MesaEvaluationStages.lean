import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaAssemblyStageCertificates
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PlaneBlockCertificate

/-! # Inputs and finalization of a fixed five-plane mesa evaluation -/

namespace TFNP.QuadraticKKT.Backpropagation

open LinearFixpoint StaircaseSmoothing

abbrev MesaEvaluationInput := ((MesaOracle × Nat) × (Nat × Nat × Nat)) × List Nat

abbrev PlaneInput := ((Nat × (Nat × Nat × Nat)) × Nat) × List Nat

def startMesaEvaluation (input : MesaEvaluationInput) : AssemblyState :=
  ([], input.1.1.2, [])

def mesaEvaluationOracle (input : MesaEvaluationInput) : MesaOracle :=
  input.1.1.1

def planeArguments (input : MesaEvaluationInput × AssemblyState × Nat) : PlaneInput :=
  let width := input.1.1.1.1.coefficientWidth.length
  (((input.2.1.2.1, input.1.1.2), width), input.1.2.drop (3 * width * input.2.2))

def finishMesaEvaluation (input : MesaOracle × AssemblyState) : ClippedBlock :=
  let oracle := input.1
  let planes := input.2
  let choose := minBlock planes.2.1 (planes.2.2.headD 0) (planes.2.2.drop 1)
  let capacity := powerFor (2, oracle.coefficientWidth)
  let gain : Rational := ⟨4 * (capacity : Int), oracle.scale.precision⟩
  let bias : Rational := ⟨-2 * (capacity : Int), oracle.scale.precision⟩
  let clamp := scaleGate choose.output gain bias
  let buffered := scaleGate choose.next ⟨1,2⟩ ⟨1,4⟩
  ⟨planes.1 ++ choose.gates ++ [clamp, buffered], choose.next + 2, choose.next + 1⟩

def evaluationPlane (input : MesaEvaluationInput) (state : AssemblyState) (field : Nat) :
    AssemblyState :=
  let args := planeArguments (input, state, field)
  appendSector (state, planeBlock args.1.1.1 args.1.1.2 args.1.2 args.2)

theorem evaluateMesaBlock_eq_stages (input : MesaEvaluationInput) :
    evaluateMesaBlock input.1.1.1 input.1.1.2 input.1.2 input.2 =
      finishMesaEvaluation (mesaEvaluationOracle input,
        (List.range 5).foldl (evaluationPlane input) (startMesaEvaluation input)) := rfl

ptime_encoding mesaEvaluationInputEncoding : MesaEvaluationInput
ptime_encoding assemblyPlaneIndexEncoding : AssemblyState × Nat
ptime_encoding planeArgumentsInputEncoding : MesaEvaluationInput × AssemblyState × Nat
ptime_encoding finishMesaEvaluationInputEncoding : MesaOracle × AssemblyState

set_option maxRecDepth 10000

ptime_compile_compact startMesaEvaluation
ptime_compile_compact mesaEvaluationOracle
ptime_compile_compact planeArguments
ptime_compile_compact finishMesaEvaluation

end TFNP.QuadraticKKT.Backpropagation
