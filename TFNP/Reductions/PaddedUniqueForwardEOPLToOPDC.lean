import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.RecoveryCertificate
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Synthesis

/-!
# Padded forward lines reduce to OPDC

Each block of grid coordinates bisects a potential interval by guessing
its midpoint vertex. A fixed point reaches the end of the padded line.
Duplicate fixed points or opposing directions in a slice exhibit a
collision at one midpoint, unless the search has exposed a bad step.

## References

Fearnley, Gordon, Mehta and Savani, Lemmas 23 and 24 of
[Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.PaddedLineBisection

noncomputable def reduction : Reduction PaddedUniqueForwardEOPL.problem OPDC.problem :=
  Reduction.ofCompiled buildCube recoverProjected ⟨buildCubeCertificate⟩ recoveryFrame
    ⟨recoverProjectedCertificate⟩ correct

end TFNP.PaddedLineBisection
