import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldProgram

/-! # Polynomial-time programs for the folded Tucker instance -/

namespace TFNP.StrongTuckerFolding

open PTime.Encoding

def foldedInputAxes (x : Tucker.Instance) : List Unit := (gridBounds x).flatMap fun _ => [(), (), ()]
def foldedOutputAxes (x : Tucker.Instance) : List Unit := (gridBounds x).map fun _ => ()

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding foldedLabelInputEncoding : Tucker.Instance × Bits
ptime_compile foldedInputAxes as foldedTuckerInputs
ptime_compile foldedOutputAxes as foldedTuckerOutputs

end TFNP.StrongTuckerFolding
