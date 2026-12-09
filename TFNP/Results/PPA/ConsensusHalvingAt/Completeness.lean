import TFNP.Results.PPA.ConsensusHalvingAt.Containment
import TFNP.Results.PPA.ConsensusHalvingAt.Hardness

/-! # PPA-completeness at fixed positive tolerances below one fifth -/

namespace TFNP

theorem consensusHalvingAt_ppaComplete (epsilon : Rational)
    (denominator : 0 < epsilon.denominator) (positive : 0 < epsilon.numerator) (small : epsilon.toRat < 1 / 5) :
    PPAComplete (consensusHalvingAt epsilon) :=
  ⟨consensusHalvingAt_inPPA epsilon, consensusHalvingAt_ppaHard epsilon denominator positive small⟩

end TFNP
