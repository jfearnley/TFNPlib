import TFNP.Problems.ReBimatrix.Verifier
import TFNP.Reductions.RePolymatrixToReBimatrix
import TFNP.Results.PPAD.RePolymatrix.Hardness

/-!
# PPAD-hardness of the restricted {0,1,2,8} bimatrix game

For a fixed coefficient δ below one half, use tolerance δ/(24m),
where m is the number of actions per player.

## References

Batziou, Fearnley, Ghosh and Savani, Theorem 2 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP

theorem reBimatrix_ppadHard (δ : Rational) (threshold : δ.toRat < 1 / 2) :
    PPADHard (reBimatrix (RePolymatrixToReBimatrix.bimatrixAccuracy δ.toRat)) :=
  (rePolymatrix_ppadHard δ threshold).elim fun r =>
    ⟨(rePolymatrixToReBimatrixReduction δ threshold).comp r⟩

end TFNP
