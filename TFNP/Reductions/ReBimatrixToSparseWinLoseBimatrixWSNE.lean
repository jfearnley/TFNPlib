import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.ReBimatrixToStageOne
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageOneToStageThreeReady
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixStageThreeReadyToSparseWinLoseBimatrixWSNE

/-!
# Restricted bimatrix reduces to 3-sparse win–lose equilibrium

Starting at tolerance `1 / (96m)` for `m` actions per player, the
level-eight and level-four simulations produce stages one and two.
The dual simulation produces stage three, where a column without a
two has at most three nonzero entries. This invariant permits the
final type-two simulations. The two type-two passes
give the 3-sparse win–lose game. Recovery reverses the passes and
rounds profiles to fit the witness budget at each stage.

The internal stages specify the payoff shapes and tolerances used by
the certified steps. This module exposes the reduction between the
restricted bimatrix and sparse win–lose problems.

## References

Batziou, Fearnley, Ghosh and Savani, §6 and Appendix E of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE

/-- The fixed restricted-game coefficient in the hardness route. -/
abbrev sourceCoefficient : Rational := Internal.ReBimatrixToStageOne.coefficient

theorem sourceCoefficient_lt_half : sourceCoefficient.toRat < 1 / 2 := by
  change (⟨1, 4⟩ : Rational).toRat < 1 / 2
  norm_num [Rational.toRat_eq_div]

abbrev sourceAccuracy : Nat → Rat := Internal.ReBimatrixToStageOne.sourceAccuracy

/-- The tolerance indexed by the larger action count of the sparse game. -/
abbrev winLoseAccuracy : Nat → Rat := Internal.TypeTwoColumnSimulation.winLoseAccuracy

theorem winLoseAccuracy_pos (actions : Nat) : 0 < winLoseAccuracy actions :=
  Internal.TypeTwoColumnSimulation.winLoseAccuracy_pos actions

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE

namespace TFNP

open ReBimatrixToSparseWinLoseBimatrixWSNE in
/-- The certified reduction from restricted bimatrix equilibrium to
well-supported equilibrium in 3-sparse win–lose games. -/
def reBimatrixToSparseWinLoseBimatrixWSNEReduction :
    Reduction (ReBimatrix.problem sourceAccuracy)
      (SparseWinLoseBimatrixWSNE.problem winLoseAccuracy) :=
  Internal.bimatrixStageThreeReadyToSparseWinLoseBimatrixWSNEReduction.comp
    (Internal.bimatrixStageOneToStageThreeReadyReduction.comp Internal.reBimatrixToStageOneReduction)

end TFNP
