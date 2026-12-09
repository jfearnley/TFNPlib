import TFNP.Problems.ConsensusHalving.Verifier
import TFNP.Reductions.ConsensusHalvingToTucker
import TFNP.Results.PPA.Tucker.Containment

/-! # Consensus Halving is in PPA via Tucker -/

namespace TFNP

theorem consensusHalving_inPPA : InPPA consensusHalving :=
  tucker_inPPA.elim fun r => ⟨r.comp ConsensusHalving.toTucker⟩

end TFNP
