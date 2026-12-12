import TFNP.Problems.BimatrixStageThree
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier

/-! # PTime verifier for stage-three bimatrix games -/

namespace TFNP

def bimatrixStageThree (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageThree.problem accuracy,
    ⟨SparseWinLoseBimatrixWSNE.verifierFor (BimatrixStageThree.WellFormed accuracy)⟩⟩

end TFNP
