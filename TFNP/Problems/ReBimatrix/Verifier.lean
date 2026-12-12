import TFNP.Problems.ReBimatrix
import TFNP.Problems.BimatrixWSNE.Verifier

/-! # PTime verifier for the restricted {0,1,2,8} bimatrix game -/

namespace TFNP

def reBimatrix (accuracy : Nat → Rat) : FNPProblem :=
  ⟨ReBimatrix.problem accuracy, ⟨BimatrixWSNE.verifierFor (ReBimatrix.WellFormed accuracy)⟩⟩

end TFNP
