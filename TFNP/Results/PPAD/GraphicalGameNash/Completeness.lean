import TFNP.Results.PPAD.GraphicalGameNash.Containment
import TFNP.Results.PPAD.GraphicalGameNash.Hardness

/-! # PPAD-completeness of two-action graphical-game Nash approximation -/

namespace TFNP

open GraphicalGame

theorem graphicalGameNash_ppadComplete (ε : Rational)
    (positive : 0 < ε.toRat) (small : ε.toRat < 1 / 2) :
    PPADComplete (graphicalGameNash ε) := by
  have den := toleranceDenPositive positive
  exact ⟨graphicalGameNash_inPPAD ε den positive, graphicalGameNash_ppadHard ε den positive.le small⟩

theorem winLoseGraphicalGameNash_ppadComplete (ε : Rational)
    (positive : 0 < ε.toRat) (small : ε.toRat < 1 / 2) :
    PPADComplete (winLoseGraphicalGameNash ε) := by
  have den := toleranceDenPositive positive
  exact ⟨winLoseGraphicalGameNash_inPPAD ε den positive, winLoseGraphicalGameNash_ppadHard ε den positive.le small⟩

end TFNP
