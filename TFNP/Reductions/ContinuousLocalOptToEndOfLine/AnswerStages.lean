import TFNP.Data.Circuit.RationalTrace.WeightedEvaluation
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.CellAnswer
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.GridWalk
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-! # Executable stages of continuous witness recovery -/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.TM PTime.Encoding LinearFixpoint RationalCircuit Kuhn

abbrev DisplacementAnswerInput := Instance × Bits

structure SampleState where
  data : InstanceData
  key : GridKey
  usable : Bool
  index : Nat
  reversed : List UpdateSample
  deriving BinaryEncoding

def displacementWireKey (d : InstanceData) (wires : Bits) : GridKey :=
  unpackKey ([(),(),()],displacementGridTicks d,wires)

def prepareSamples (input : DisplacementAnswerInput) : SampleState :=
  let (x,wires) := input
  ⟨x.data,displacementWireKey x.data wires,x.valid,0,[]⟩

def nextSamplePoint (state : SampleState) : RationalPoint :=
  displacementPointFromKey (displacementMesh state.data,state.key,state.index)

def nextSampleInput (state : SampleState) : WeightedEvaluationInput :=
  (state.data.update,(nextSamplePoint state).coordinates)

def addSample (input : SampleState × List Rational) : SampleState :=
  let (state,trace) := input
  ⟨state.data,state.key,state.usable,state.index+1,⟨nextSamplePoint state,trace⟩ :: state.reversed⟩

def sampleTick (state : SampleState) : SampleState := addSample (state,evaluateWeighted (nextSampleInput state))

structure CellWitnessData where
  data : InstanceData
  usable : Bool
  anchor : UpdateSample
  samples : List UpdateSample
  deriving BinaryEncoding

def saveSamples (state : SampleState) : CellWitnessData :=
  let samples := state.reversed.reverse
  let default : UpdateSample := ⟨nextSamplePoint state,[]⟩
  ⟨state.data,state.usable,samples.headD default,samples⟩

def anchorPotentialInput (data : CellWitnessData) : WeightedEvaluationInput :=
  (data.data.potential,data.anchor.point.coordinates)

def updatedPotentialInput (data : CellWitnessData) : WeightedEvaluationInput :=
  (data.data.potential,(data.data.updateAt data.anchor.traceValues).coordinates)

def finishDisplacementAnswer (input : CellWitnessData × (List Rational × List Rational)) : Answer :=
  let (state,potential,afterUpdate) := input
  if state.usable then makeCellAnswer (state.data,state.anchor,state.samples,potential,afterUpdate)
  else .invalidInstance

def displacementAnswerProgram (input : DisplacementAnswerInput) : Answer :=
  let saved := saveSamples (sampleTick (sampleTick (sampleTick (sampleTick (prepareSamples input)))))
  finishDisplacementAnswer (saved,evaluateWeighted (anchorPotentialInput saved),evaluateWeighted (updatedPotentialInput saved))

ptime_encoding displacementAnswerInputEncoding : DisplacementAnswerInput
ptime_encoding sampleStateEncoding : SampleState
ptime_encoding sampleTraceFrameEncoding : SampleState × List Rational
ptime_encoding cellWitnessDataEncoding : CellWitnessData
ptime_encoding displacementPotentialPairEncoding : List Rational × List Rational
ptime_encoding displacementAnswerFrameEncoding : CellWitnessData × (List Rational × List Rational)

ptime_compile prepareSamples
ptime_compile nextSampleInput
ptime_compile addSample
ptime_compile saveSamples
ptime_compile anchorPotentialInput
ptime_compile updatedPotentialInput
ptime_compile finishDisplacementAnswer

end TFNP.ContinuousLocalOpt
