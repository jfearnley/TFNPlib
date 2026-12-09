import TFNP.Reductions.ConsensusHalvingAtToConsensusHalving
import TFNP.Results.PPA.ConsensusHalvingAt.Hardness

/-! # Consensus Halving is PPA-hard by allowing a fixed tolerance of one tenth -/

namespace TFNP

theorem consensusHalving_ppaHard : PPAHard consensusHalving := by
  let epsilon : Rational := ⟨1, 10⟩
  have small : epsilon.toRat < 1 / 5 := by norm_num [epsilon, Rational.toRat_eq_div]
  exact (consensusHalvingAt_ppaHard epsilon (by decide) (by decide) small).elim fun r =>
    ⟨(ConsensusHalving.fixedToGeneral epsilon).comp r⟩

end TFNP
