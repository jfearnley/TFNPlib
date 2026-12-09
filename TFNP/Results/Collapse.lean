import TFNP.Classes.CLS
import TFNP.Results.CLS.EndOfPotentialLine.Containment
import TFNP.Results.Containments
import TFNP.Results.EitherSolution

/-!
# Class equalities and their reduction criteria

The common SinkOfDag-or-EndOfLine problem generates the intersection.
These theorems express the equality proofs as reductions on the exact
defining problems used in the catalogue.

## References

Göös et al., Theorem 1 of
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761), and
Fearnley, Goldberg, Hollender and Savani,
[The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929).
-/

namespace TFNP

theorem eopl_eq_cls : EOPL = CLS :=
  Set.Subset.antisymm eopl_subset_cls cls_subset_eopl

theorem cls_eq_ppad_inter_pls : CLS = PPAD ∩ PLS :=
  eopl_eq_cls.symm.trans eopl_eq_inter

theorem ueopl_subset_cls : UEOPL ⊆ CLS :=
  fun _ h => eopl_subset_cls (ueopl_subset_eopl h)

theorem eopl_eq_inter_iff :
    EOPL = PPAD ∩ PLS ↔
      (sinkOfDagOrEndOfLine : Problem) ≤ₛ (endOfPotentialLine : Problem) := by
  constructor
  · intro eq
    apply GeneratedBy.subset_iff.mp
    rw [sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
    exact eq.symm.subset
  · intro r
    apply Set.Subset.antisymm eopl_subset_ppad_inter_pls
    rw [← sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
    exact GeneratedBy.subset_iff.mpr r

theorem cls_eq_inter_iff :
    CLS = PPAD ∩ PLS ↔
      (continuousLocalOpt : Problem) ≤ₛ (sinkOfDagOrEndOfLine : Problem) ∧
      (sinkOfDagOrEndOfLine : Problem) ≤ₛ (continuousLocalOpt : Problem) := by
  rw [← sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
  constructor
  · intro eq
    exact ⟨GeneratedBy.subset_iff.mp eq.subset, GeneratedBy.subset_iff.mp eq.symm.subset⟩
  · rintro ⟨forward, back⟩
    exact Set.Subset.antisymm (GeneratedBy.subset_iff.mpr forward) (GeneratedBy.subset_iff.mpr back)

theorem cls_eq_inter_iff_intersection_reduces :
    CLS = PPAD ∩ PLS ↔
      (sinkOfDagOrEndOfLine : Problem) ≤ₛ (continuousLocalOpt : Problem) := by
  constructor
  · intro eq
    apply GeneratedBy.subset_iff.mp
    rw [sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
    exact eq.symm.subset
  · intro r
    apply Set.Subset.antisymm cls_subset_ppad_inter_pls
    rw [← sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
    exact GeneratedBy.subset_iff.mpr r

end TFNP
