import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.RecoveryCertificate
import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Synthesis

/-!
# Unit-increment forward lines reduce to padded forward lines

Every endpoint or bad step starts a tail. Every tail reaches the same
largest potential and remembers the original solution that started it.
This is the forward-line version of the padding in Lemma 22 of Fearnley,
Gordon, Mehta and Savani, [Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.ForwardLinePadding

noncomputable def reduction : Reduction (UniqueForwardEOPL.problem true) PaddedUniqueForwardEOPL.problem :=
  Reduction.ofCompiled buildInstance recover ⟨buildInstanceCertificate⟩ recoveryFrame
    ⟨recoverPaddedLineAnswer_tm_certificate⟩ correct

end TFNP.ForwardLinePadding
