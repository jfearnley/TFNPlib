import TFNP.Results.PPAD.GraphicalGameWSNE.Containment
import TFNP.Results.PPAD.GraphicalGameWSNE.Hardness

/-! # PPAD-completeness of two-action graphical-game well-supported approximation -/

namespace TFNP

open GraphicalGame

theorem graphicalGameWSNE_ppadComplete (ε : Rational)
    (positive : 0 < ε.toRat) (small : ε.toRat < 1) :
    PPADComplete (graphicalGameWSNE ε) := by
  have den := toleranceDenPositive positive
  exact ⟨graphicalGameWSNE_inPPAD ε den positive, graphicalGameWSNE_ppadHard ε den positive.le small⟩

theorem winLoseGraphicalGameWSNE_ppadComplete (ε : Rational)
    (positive : 0 < ε.toRat) (small : ε.toRat < 1) :
    PPADComplete (winLoseGraphicalGameWSNE ε) := by
  have den := toleranceDenPositive positive
  exact ⟨winLoseGraphicalGameWSNE_inPPAD ε den positive, winLoseGraphicalGameWSNE_ppadHard ε den positive.le small⟩

end TFNP
