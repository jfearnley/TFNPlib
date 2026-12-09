import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.Synthesis
import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.RecoveryCertificate

/-!
# Unit-increment UniqueForwardEOPL reduces to UniqueEndOfPotentialLine

The two directions of a reversible pebbling move supply the successor and
predecessor circuits. The schedule time supplies the increasing potential.
An unsuccessful move exposes a bad source step or two source vertices at the
same potential. Different configurations of the same time also expose such
a pair.

## References

Fearnley, Gordon, Mehta and Savani, Appendix B.3 of
[Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.ForwardLinePebbling

noncomputable def reduction : Reduction (UniqueForwardEOPL.problem true) UniqueEndOfPotentialLine.problem :=
  Reduction.ofCompiled buildInstance recover ⟨buildInstanceCertificate⟩
    recoveryFrame ⟨recoverPebbleAnswer_tm_certificate⟩ correct

end TFNP.ForwardLinePebbling
