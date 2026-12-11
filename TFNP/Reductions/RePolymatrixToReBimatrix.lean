import TFNP.Reductions.RePolymatrixToReBimatrix.CertifiedMaps
import TFNP.Reductions.RePolymatrixToReBimatrix.SourcePayoffs
import TFNP.Reductions.RePolymatrixToReBimatrix.WitnessSize

/-!
# Restricted polymatrix reduces to restricted bimatrix equilibrium

Use the primary pairs and cyclic secondary payoffs from Section 5.
Recover each source probability by conditioning on its pair. The
equilibrium comparison and bit-length bound apply to every target
profile accepted by the verifier.

## References

Batziou, Fearnley, Ghosh and Savani, Theorem 2 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP

open Polymatrix RePolymatrixToReBimatrix

def rePolymatrixToReBimatrixReduction (δ : Rational) (threshold : δ.toRat < 1 / 2) :
    Reduction (RePolymatrix.problem δ) (ReBimatrix.problem (bimatrixAccuracy δ.toRat)) where
  map := targetInstance δ
  recover := recoveredAnswer
  map_certified := targetInstance_certified δ
  recover_certified := recoveredAnswer_certified
  correct x p accepted := by
    have checked : SparseWinLoseBimatrixWSNE.check (buildData δ x.val) p = true := accepted
    obtain ⟨budget, equilibrium⟩ := Bool.and_eq_true_iff.mp checked
    have size : probabilityProfileSize p ≤ SparseWinLoseBimatrixWSNE.witnessLimit (buildGame x.val) :=
      of_decide_eq_true budget
    exact Bool.and_eq_true_iff.mpr
      ⟨recoverProfile_checkBudget x p size, recoverProfile_checkProfile δ threshold x p equilibrium⟩

end TFNP
