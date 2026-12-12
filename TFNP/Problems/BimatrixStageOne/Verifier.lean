import TFNP.Problems.BimatrixStageOne
import TFNP.Problems.BimatrixWSNE.Verifier

/-! # PTime verifier for stage-one bimatrix games -/

namespace TFNP

def bimatrixStageOne (accuracy : Nat → Rat) : FNPProblem :=
  ⟨BimatrixStageOne.problem accuracy,
    ⟨BimatrixWSNE.verifierFor (BimatrixStageOne.WellFormed accuracy)⟩⟩

end TFNP
