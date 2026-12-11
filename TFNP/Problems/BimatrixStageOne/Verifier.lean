import TFNP.Problems.BimatrixStageOne
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier

/-! # PTime verifier for stage-one bimatrix games -/

namespace TFNP

def bimatrixStageOne (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageOne.problem accuracy,
    ⟨SparseWinLoseBimatrixWSNE.verifierFor (BimatrixStageOne.WellFormed accuracy)⟩⟩

end TFNP
