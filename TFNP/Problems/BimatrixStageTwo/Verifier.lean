import TFNP.Problems.BimatrixStageTwo
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier

/-! # PTime verifier for stage-two bimatrix games -/

namespace TFNP

def bimatrixStageTwo (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageTwo.problem accuracy,
    ⟨SparseWinLoseBimatrixWSNE.verifierFor (BimatrixStageTwo.WellFormed accuracy)⟩⟩

end TFNP
