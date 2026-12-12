import TFNP.Results.PPAD.DiscreteBrouwer2D.Hardness
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash

/-! # Exact Nash equilibrium on a path with at most 400 actions is PPAD-hard -/

namespace TFNP

theorem pathPolymatrixNash_ppadHard : PPADHard (pathPolymatrixNash 400) :=
  ⟨discreteBrouwer2DToPathPolymatrixNashReduction.comp endOfLineToDiscreteBrouwer2DReduction⟩

end TFNP
