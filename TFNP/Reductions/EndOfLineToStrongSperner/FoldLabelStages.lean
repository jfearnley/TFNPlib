import TFNP.Reductions.EndOfLineToStrongSperner.CompactFoldLabel
import TFNP.Reductions.EndOfLineToStrongSperner.FoldedPointProgram
import TFNP.Reductions.EndOfLineToStrongSperner.FoldScanCertificate

/-! # Assemble the inputs to the two fold scans and cap replays -/

namespace TFNP.PlanarPath

open PTime.Encoding

abbrev LabelSchedule := Nat × List FoldStep

structure FoldLabelData where
  source : EndOfLine.Instance
  steps : List FoldStep
  coordinates : Nat × List Nat × Nat × List Nat
  deriving BinaryEncoding

def prepareLabelData (input : FoldedPointInput × LabelSchedule) : FoldLabelData :=
  let ((source,coords),(last,steps)) := input
  ⟨source,steps,readFoldedPoint last steps.length coords⟩

def labelXScan (data : FoldLabelData) : FoldScanInput :=
  (data.coordinates.2.2.1,data.coordinates.2.2.2,data.steps)

def labelYScan (data : FoldLabelData) : FoldScanInput :=
  (data.coordinates.1,data.coordinates.2.1,data.steps)

structure FoldLabelScans where
  source : EndOfLine.Instance
  paddedX : Nat
  xAux : List Nat
  restored : GridPoint
  xMarks : List FoldMark
  yMarks : List FoldMark
  deriving BinaryEncoding

abbrev LabelScanFrame := FoldLabelData × (FoldMarks × FoldMarks)

def saveLabelScans (input : LabelScanFrame) : FoldLabelScans :=
  let (data,scanX,scanY) := input
  ⟨data.source,data.coordinates.2.2.1,data.coordinates.2.2.2,
    ⟨scanX.1,scanY.1⟩,scanX.2.2,scanY.2.2⟩

def readLabelScans (data : FoldLabelData) : FoldLabelScans :=
  saveLabelScans (data,markAxis (labelXScan data),markAxis (labelYScan data))

def askBaseSigns (state : FoldLabelScans) : EndOfLine.Instance × GridPoint :=
  (state.source,state.restored)

abbrev LabelReplayFrame := FoldLabelScans × Bits

def startLabelX (input : LabelReplayFrame) : FoldReplayInput :=
  let (state,base) := input
  ([],[state.restored.y == 0],state.xMarks,base)

def startLabelY (input : LabelReplayFrame) : FoldReplayInput :=
  let (state,base) := input
  (state.xAux.map (· == 0) ++ [state.paddedX == 0],[],state.yMarks,base)

def replayLabelScans (scans : FoldLabelScans) : Bits :=
  let initial := refinedSignPair (askBaseSigns scans)
  let horizontal := replayFoldMarks (startLabelX (scans,initial))
  replayFoldMarks (startLabelY (scans,horizontal))

theorem compactFoldedPathLabel_staged (input : FoldedPointInput) :
    compactFoldedPathLabel input =
      replayLabelScans (readLabelScans (prepareLabelData (input,axisFoldSchedule (refinementWidth input)))) := by
  rcases input with ⟨source,coords⟩
  rfl

ptime_encoding labelDataFrameEncoding : FoldedPointInput × LabelSchedule
ptime_encoding pairedFoldMarksEncoding : FoldMarks × FoldMarks
ptime_encoding labelScanFrameEncoding : LabelScanFrame
ptime_encoding labelReplayFrameEncoding : LabelReplayFrame
ptime_encoding replayInputEncoding : FoldReplayInput
ptime_encoding labelSignsEncoding : Bits

ptime_compile prepareLabelData
ptime_compile labelXScan
ptime_compile labelYScan
ptime_compile saveLabelScans
ptime_compile askBaseSigns
ptime_compile startLabelX
ptime_compile startLabelY

end TFNP.PlanarPath
