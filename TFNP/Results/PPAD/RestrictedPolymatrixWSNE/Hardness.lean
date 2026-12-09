import TFNP.Problems.RestrictedPolymatrixWSNE.Verifier
import TFNP.Results.PPAD.RestrictedPureCircuit.Hardness
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE

/-!
# PPAD-hardness of restricted polymatrix well-supported equilibrium

The additive threshold is strict. Each game is bipartite with degree at
most three and two actions per player.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Theorem 4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://doi.org/10.1145/3678166).
-/

namespace TFNP

theorem restrictedPolymatrixWSNE_ppadHard (ε : Rational) (threshold : ε.toRat < 1/3) :
    PPADHard (restrictedPolymatrixWSNE ε) :=
  restrictedPureCircuit_ppadHard.elim fun r =>
    ⟨(restrictedPureCircuitToRestrictedPolymatrixWSNEReduction ε threshold).comp r⟩

end TFNP
