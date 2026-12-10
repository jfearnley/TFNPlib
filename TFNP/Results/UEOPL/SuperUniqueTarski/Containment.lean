import TFNP.Problems.SuperUniqueTarski.Verifier
import TFNP.Reductions.SuperUniqueTarskiToOPDC
import TFNP.Results.UEOPL.OPDC.Containment

/-!
# Super-Unique-Tarski is in UEOPL

Membership follows from the reduction to OPDC and its UEOPL containment theorem.

## References

John Fearnley and Rahul Savani, Theorem 10 of
[Super Unique Tarski is in UEOPL](https://arxiv.org/abs/2411.05666v3).
-/

namespace TFNP

theorem superUniqueTarski_inUEOPL : InUEOPL superUniqueTarski :=
  opdc_inUEOPL.elim fun r => ⟨r.comp superUniqueTarskiToOPDCReduction⟩

end TFNP
