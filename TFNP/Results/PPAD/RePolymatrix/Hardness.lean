import TFNP.Problems.RePolymatrix.Verifier
import TFNP.Reductions.RestrictedPureCircuitToRePolymatrix
import TFNP.Results.PPAD.RestrictedPureCircuit.Hardness

/-!
# PPAD-hardness of the paper's restricted polymatrix game

The threshold is strict at one half. The reduction from the library's
RestrictedPureCircuit uses the integer payoff gadgets of Appendix A.

## References

Batziou, Fearnley, Ghosh and Savani, Theorem 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP

theorem rePolymatrix_ppadHard (ε : Rational) (threshold : ε.toRat < 1 / 2) :
    PPADHard (rePolymatrix ε) :=
  restrictedPureCircuit_ppadHard.elim fun r =>
    ⟨(restrictedPureCircuitToRePolymatrixReduction ε threshold).comp r⟩

end TFNP
