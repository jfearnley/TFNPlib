import TFNP.Reductions.EndOfLineToStrongSperner.CompactFoldHistory

/-! # Certify the scan that records the cap decisions -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

abbrev FoldScanInput := Nat × List Nat × List FoldStep
abbrev FoldReadings := Nat × List Nat × List FoldReading
abbrev FoldMarks := Nat × List Nat × List FoldMark

def readFold (input : FoldReadings × FoldStep) : FoldReadings :=
  let ((axis,aux,readings),step) := input
  let point : GridPoint := ⟨axis,aux.headD 0⟩
  let decoded := min step.originalLast (snakeDecode step.chunk point)
  (decoded,aux.tail,⟨point,step.chunk⟩::readings)

def readFoldAxis (input : FoldScanInput) : FoldReadings :=
  let (axis,aux,steps) := input
  steps.foldl (fun state step => readFold (state,step)) (axis,aux,[])

def writeFoldMarks (state : FoldReadings) : FoldMarks := (state.1,state.2.1,state.2.2.map FoldReading.mark)

theorem writeFoldMarks_eq (input : FoldScanInput) : writeFoldMarks (readFoldAxis input) = markAxis input := by
  have run (steps : List FoldStep) (state : FoldReadings) :
      writeFoldMarks (steps.foldl (fun value step => readFold (value,step)) state) =
        steps.foldl (fun value step => markFold (value,step)) (writeFoldMarks state) := by
    induction steps generalizing state with
    | nil => rfl
    | cons step rest ih => exact ih (readFold (state,step))
  rcases input with ⟨axis,aux,steps⟩
  exact run steps (axis,aux,[])

ptime_source_fold_profile readFoldAxis as readingModel
end TFNP.PlanarPath
