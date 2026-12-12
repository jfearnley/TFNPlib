import TFNP.Results.PPAD.SparseWinLoseBimatrix.Containment
import TFNP.Results.PPAD.SparseWinLoseBimatrix.Hardness

/-!
# PPAD-completeness of approximate Nash equilibrium in 3-sparse win–lose games

Batziou, Fearnley, Ghosh and Savani, Corollary 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2).
-/

namespace TFNP

open ReBimatrixToSparseWinLoseBimatrixWSNE (winLoseAccuracy)
open SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix (nashAccuracy)

theorem sparseWinLoseBimatrix_ppadComplete :
    PPADComplete (sparseWinLoseBimatrix (nashAccuracy winLoseAccuracy)) :=
  ⟨sparseWinLoseBimatrix_inPPAD _ (fun _ => by unfold nashAccuracy; positivity), sparseWinLoseBimatrix_ppadHard⟩

end TFNP
