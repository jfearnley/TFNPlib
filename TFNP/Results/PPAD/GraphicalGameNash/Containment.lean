import TFNP.Reductions.GraphicalGameNashToWSNE
import TFNP.Results.PPAD.GraphicalGameWSNE.Containment

/-! # Approximate Nash equilibrium is in PPAD via well-supported equilibrium -/

namespace TFNP

open GraphicalGame

theorem graphicalGameNash_inPPAD (ε : Rational) (den : 0 < ε.denominator) (positive : 0 < ε.toRat) :
    InPPAD (graphicalGameNash ε) :=
  GeneratedBy.of_reduction (graphicalGameWSNE_inPPAD ε den positive)
    ⟨nashToWellSupported ε den positive.le WellFormed (fun _ h => h)⟩

theorem winLoseGraphicalGameNash_inPPAD (ε : Rational) (den : 0 < ε.denominator) (positive : 0 < ε.toRat) :
    InPPAD (winLoseGraphicalGameNash ε) :=
  GeneratedBy.of_reduction (winLoseGraphicalGameWSNE_inPPAD ε den positive)
    ⟨nashToWellSupported ε den positive.le WinLose (fun _ h => h.1)⟩

end TFNP
