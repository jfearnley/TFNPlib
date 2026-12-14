import TFNP.Problems.GraphicalGame.Verifier
import TFNP.Reductions.GraphicalGameToBrouwer
import TFNP.Results.PPAD.Brouwer.Containment

/-! # Well-supported equilibrium is in PPAD for every positive tolerance -/

namespace TFNP

open GraphicalGame

theorem graphicalGameWSNE_inPPAD (ε : Rational) (den : 0 < ε.denominator) (positive : 0 < ε.toRat) :
    InPPAD (graphicalGameWSNE ε) :=
  GeneratedBy.of_reduction brouwer_inPPAD
    ⟨GraphicalGameToBrouwer.reduction ε den positive WellFormed (fun _ h => h)⟩

theorem winLoseGraphicalGameWSNE_inPPAD (ε : Rational) (den : 0 < ε.denominator) (positive : 0 < ε.toRat) :
    InPPAD (winLoseGraphicalGameWSNE ε) :=
  GeneratedBy.of_reduction brouwer_inPPAD
    ⟨GraphicalGameToBrouwer.reduction ε den positive WinLose (fun _ h => h.1)⟩

end TFNP
