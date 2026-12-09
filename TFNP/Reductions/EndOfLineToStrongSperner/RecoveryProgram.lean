import TFNP.Reductions.EndOfLineToStrongSperner.FoldedPointProgram
import TFNP.Reductions.EndOfLineToStrongSperner.SampleRecovery

/-! # Fixed stages for checking neighboring line vertices -/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)
open PTime PTime.Encoding PTime.TM

abbrev NearbyInput := EndOfLine.Instance × GridPoint
abbrev FoldedRecoveryInput := EndOfLine.Instance × StrongSperner.Answer

structure NearbyChecks where
  source : EndOfLine.Instance
  index : Nat
  reversed : List Bool
  deriving BinaryEncoding

def beginNearby (input : NearbyInput) : NearbyChecks :=
  ⟨input.1,colorAddress (input.2.y/16)/6,[]⟩

def askNearby (state : NearbyChecks) : EndOfLine.Instance × EndOfLine.Answer :=
  let i := match state.reversed with
    | [] => state.index-1
    | [_] => state.index
    | _ => state.index+1
  (state.source,.vertex (bitsAt state.source i))

def saveNearby (input : NearbyChecks × Bool) : NearbyChecks :=
  ⟨input.1.source,input.1.index,input.2::input.1.reversed⟩

def tickNearby (state : NearbyChecks) : NearbyChecks := saveNearby (state,EndOfLine.check (askNearby state))

def finishNearby (state : NearbyChecks) : EndOfLine.Answer :=
  let x := state.source
  let i := state.index
  if !x.valid then .invalidInstance
  else if !inverseAt x x.zero then .vertex x.zero
  else if state.reversed[2]?.getD false then .vertex (bitsAt x (i-1))
  else if state.reversed[1]?.getD false then .vertex (bitsAt x i)
  else if state.reversed[0]?.getD false then .vertex (bitsAt x (i+1))
  else .vertex x.zero

def stagedNearby (input : NearbyInput) : EndOfLine.Answer :=
  finishNearby (tickNearby (tickNearby (tickNearby (beginNearby input))))

def coordinatesForAnswer (input : FoldedRecoveryInput) : FoldedPointInput :=
  (input.1,firstFoldedCoordinates input.2)

def sourceForAnswer (input : FoldedRecoveryInput) : EndOfLine.Instance := input.1

ptime_encoding nearbyInputEncoding : NearbyInput
ptime_encoding nearbyCheckFrameEncoding : NearbyChecks × Bool
ptime_encoding nearbyBoolEncoding : Bool
ptime_encoding foldedRecoveryInputEncoding : FoldedRecoveryInput

ptime_compile_compact [
  beginNearby,
  askNearby,
  saveNearby,
  finishNearby,
  coordinatesForAnswer,
  sourceForAnswer
]

end TFNP.PlanarPath
