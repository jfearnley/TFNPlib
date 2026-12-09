import TFNP.Problems.NDStrongTucker.Verifier
import TFNP.Reductions.NDStrongTuckerToConsensusHalvingAt
import TFNP.Results.PPA.ConsensusHalvingAt.Containment

/-! # ND-Strong Tucker belongs to PPA via fixed-tolerance Consensus Halving -/

namespace TFNP

theorem ndStrongTucker_inPPA : InPPA ndStrongTucker := by
  let epsilon : Rational := ⟨1, 10⟩
  have small : epsilon.toRat < 1 / 5 := by norm_num [epsilon, Rational.toRat_eq_div]
  exact (consensusHalvingAt_inPPA epsilon).elim fun r =>
    ⟨r.comp (ndStrongTuckerToConsensusHalvingAt epsilon (by decide) (by decide) small)⟩

end TFNP
