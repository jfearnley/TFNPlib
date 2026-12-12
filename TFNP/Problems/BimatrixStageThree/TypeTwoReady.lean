import TFNP.Problems.BimatrixStageThree.Verifier

/-!
# Stage-three games ready for the type-two simulation

A column containing a two will be simulated. A column without a two
already has at most three nonzero payoffs. The level-four and dual
passes establish this additional restriction on the games they produce.

## References

Batziou, Fearnley, Ghosh and Savani, §6.3 and Appendix E, Lemma 23 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A5).
-/

namespace TFNP.BimatrixStageThree

open Polymatrix BimatrixNash
open BimatrixStageOne (two)

def ColumnReady (column : List Rational) : Prop :=
  two ∈ column ∨ ReBimatrix.nonzeroCount column ≤ 3

def MatrixReady (rows columns : Nat) (m : PayoffMatrix) : Prop :=
  ∀ j < columns, ColumnReady ((List.range rows).map fun i => m.entry i j)

def TypeTwoReady (x : Data) : Prop :=
  ∀ e ∈ x.game.edges,
    MatrixReady (x.game.actionCount 0) (x.game.actionCount 1) e.leftPayoff ∧
      MatrixReady (x.game.actionCount 1) (x.game.actionCount 0) e.rightPayoff

def readyProblem (accuracy : Nat → Rat) : Problem :=
  SparseWinLoseBimatrixWSNE.problemFor (fun x => WellFormed accuracy x ∧ TypeTwoReady x)

end TFNP.BimatrixStageThree

namespace TFNP

def bimatrixStageThreeReady (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageThree.readyProblem accuracy,
    ⟨SparseWinLoseBimatrixWSNE.verifierFor (fun x => BimatrixStageThree.WellFormed accuracy x ∧
      BimatrixStageThree.TypeTwoReady x)⟩⟩

end TFNP
