import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageThree.TypeTwoReady
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.ShapeTransport

/-!
# Column restriction needed for the type-two trigger argument

A column of four ones and no two gives each original row at most one
payoff in its encoding block. The trigger argument needs an original
row with two payoffs in that block. The level-four and dual passes preserve the needed restriction on
their outputs.

## References

Batziou, Fearnley, Ghosh and Savani, §6.3 and Appendix E, Lemma 23 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A5).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix BimatrixStageThree
open BimatrixStageOne (two)
open TypeOneColumnSimulation (SameNonzero nonzeroPayoffs)

theorem columnReady_of_sameNonzero {xs ys : List Rational} (same : SameNonzero xs ys)
    (ready : ColumnReady xs) : ColumnReady ys := by
  rcases ready with contains | count
  · have included : two ∈ nonzeroPayoffs xs := List.mem_filter.mpr ⟨contains, by decide⟩
    exact .inl (List.mem_filter.mp (same.mem_iff.mp included)).1
  · exact .inr (same.nonzeroCount ▸ count)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
