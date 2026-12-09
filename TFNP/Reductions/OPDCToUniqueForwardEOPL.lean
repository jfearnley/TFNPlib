import TFNP.Reductions.OPDCToUniqueForwardEOPL.Synthesis
import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoveryCertificate

/-!
# One-Permutation Discrete Contraction reduces to UniqueForwardEOPL

The successor advances a scheduled midpoint search on the ordered slices.
An endpoint returns the search result or a local OPDC violation. Two live
vertices at the same clock position disagree on a completed lower-slice
query, which supplies a duplicate fixed point of that slice.

## References

The reduction through UniqueForwardEOPL originates in Fearnley, Gordon,
Mehta and Savani, [Unique End of Potential Line](https://arxiv.org/abs/1811.03841),
Appendix B.1. Here the line uses a fixed schedule of midpoint queries and
keeps the query results in its vertex states.
-/

namespace TFNP

open OPDC.SliceWalk

noncomputable def opdcToUniqueForwardEOPL : Reduction OPDC.problem (UniqueForwardEOPL.problem false) :=
  Reduction.ofCompiled buildInstance recover ⟨buildInstanceCertificate⟩
    recoveryFrame ⟨recoverOPDCAnswer_tm_certificate⟩ correct

end TFNP
