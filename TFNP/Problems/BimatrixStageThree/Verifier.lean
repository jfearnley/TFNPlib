import TFNP.Problems.BimatrixStageThree
import TFNP.Problems.BimatrixWSNE.Verifier

/-! # PTime verifier for stage-three bimatrix games -/

namespace TFNP

def bimatrixStageThree (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageThree.problem accuracy,
    ⟨BimatrixWSNE.verifierFor (BimatrixStageThree.WellFormed accuracy)⟩⟩

end TFNP
