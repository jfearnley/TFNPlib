import TFNP.Results.PPA.ConsensusHalving.Containment
import TFNP.Results.PPA.ConsensusHalving.Hardness

/-! # Consensus Halving is PPA-complete -/

namespace TFNP

theorem consensusHalving_ppaComplete : PPAComplete consensusHalving :=
  ⟨consensusHalving_inPPA, consensusHalving_ppaHard⟩

end TFNP
