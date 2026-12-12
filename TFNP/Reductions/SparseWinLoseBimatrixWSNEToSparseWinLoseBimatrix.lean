import TFNP.Problems.SparseWinLoseBimatrixWSNE
import TFNP.Reductions.BimatrixWSNEToBimatrixNash

/-!
# Sparse well-supported equilibrium reduces to sparse approximate Nash equilibrium

Instantiate the bimatrix conversion with the sparse win–lose restriction.
The input game is carried through unchanged.

## References

Batziou, Fearnley, Ghosh and Savani, Corollary 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2).
-/

namespace TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

export BimatrixWSNEToBimatrixNash (nashAccuracy)

end TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

namespace TFNP

open BimatrixWSNEToBimatrixNash (nashAccuracy reductionFor)

def sparseWinLoseBimatrixWSNEToSparseWinLoseBimatrixReduction
    (accuracy : Nat → Rat) (positive : ∀ n, 0 < accuracy n) :
    Reduction (SparseWinLoseBimatrixWSNE.problem accuracy) (SparseWinLoseBimatrix.problem (nashAccuracy accuracy)) :=
  reductionFor accuracy positive (invariant := fun g => SparseWinLoseBimatrix.isSparseWinLose g = true)
    (by
      intro g ⟨two, e, edges, _, _⟩ sparse f hf
      rw [edges, List.mem_singleton] at hf
      subst f
      obtain ⟨left, right⟩ := SparseWinLoseBimatrix.payoffMatrices_unit g e two edges sparse
      exact ⟨fun a _ b _ => left a b, fun a _ b _ => right a b⟩)
    (fun _ => And.intro)

end TFNP
