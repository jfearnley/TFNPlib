import TFNP.Problems.BimatrixStageTwo
import TFNP.Problems.BimatrixWSNE.Verifier

/-! # PTime verifier for stage-two bimatrix games -/

namespace TFNP

def bimatrixStageTwo (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageTwo.problem accuracy,
    ⟨BimatrixWSNE.verifierFor (BimatrixStageTwo.WellFormed accuracy)⟩⟩

end TFNP
