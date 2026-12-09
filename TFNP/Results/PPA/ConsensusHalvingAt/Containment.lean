import TFNP.Reductions.ConsensusHalvingAtToConsensusHalving
import TFNP.Results.PPA.ConsensusHalving.Containment

/-! # Fixed-tolerance Consensus Halving is in PPA -/

namespace TFNP

theorem consensusHalvingAt_inPPA (epsilon : Rational) : InPPA (consensusHalvingAt epsilon) :=
  consensusHalving_inPPA.elim fun r => ⟨r.comp (ConsensusHalving.fixedToGeneral epsilon)⟩

end TFNP
