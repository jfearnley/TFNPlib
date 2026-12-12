import TFNP.Results.PPAD.PathPolymatrixNash.Containment
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash

/-! # Two-dimensional discrete Brouwer is in PPAD -/

namespace TFNP

theorem discreteBrouwer2D_inPPAD : InPPAD discreteBrouwer2D :=
  GeneratedBy.of_reduction (pathPolymatrixNash_inPPAD 400) ⟨discreteBrouwer2DToPathPolymatrixNashReduction⟩

end TFNP
