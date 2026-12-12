import TFNP.Results.PPAD.SparseWinLoseBimatrixWSNE.Containment
import TFNP.Results.PPAD.SparseWinLoseBimatrixWSNE.Hardness

/-!
# PPAD-completeness of well-supported equilibrium in 3-sparse win–lose games

Batziou, Fearnley, Ghosh and Savani, Theorem 6 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2).
-/

namespace TFNP

open ReBimatrixToSparseWinLoseBimatrixWSNE (winLoseAccuracy winLoseAccuracy_pos)

theorem sparseWinLoseBimatrixWSNE_ppadComplete :
    PPADComplete (sparseWinLoseBimatrixWSNE winLoseAccuracy) :=
  ⟨sparseWinLoseBimatrixWSNE_inPPAD winLoseAccuracy winLoseAccuracy_pos, sparseWinLoseBimatrixWSNE_ppadHard⟩

end TFNP
