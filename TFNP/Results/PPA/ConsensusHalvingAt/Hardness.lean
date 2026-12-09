import TFNP.Reductions.NDStrongTuckerToConsensusHalvingAt
import TFNP.Results.PPA.NDStrongTucker.Hardness

/-! # Consensus Halving is PPA-hard at every fixed positive tolerance below one fifth -/

namespace TFNP

theorem consensusHalvingAt_ppaHard (epsilon : Rational)
    (denominator : 0 < epsilon.denominator) (positive : 0 < epsilon.numerator) (small : epsilon.toRat < 1 / 5) :
    PPAHard (consensusHalvingAt epsilon) :=
  ndStrongTucker_ppaHard.elim fun r => ⟨(ndStrongTuckerToConsensusHalvingAt epsilon denominator positive small).comp r⟩

end TFNP
