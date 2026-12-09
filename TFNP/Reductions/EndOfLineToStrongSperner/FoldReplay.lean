import TFNP.Reductions.EndOfLineToStrongSperner.CompactFoldHistory

/-! # Replay the cap decisions using the auxiliary signs saved by the scan -/

namespace TFNP.PlanarPath

open PTime.Encoding

abbrev FoldReplayInput := Bits × Bits × List FoldMark × Bits

def replayFoldStep (before after : Bits) (state : Bits × Bits) (mark : FoldMark) : Bits × Bits :=
  replayMark (fun c older => older ++ before ++ [c == 0] ++ after) state mark

def replayFoldMarks (input : FoldReplayInput) : Bits :=
  let (before,after,marks,initial) := input
  (marks.foldl (replayFoldStep before after) ([],initial)).2

ptime_source_fold_profile replayFoldMarks as replayModel

end TFNP.PlanarPath
