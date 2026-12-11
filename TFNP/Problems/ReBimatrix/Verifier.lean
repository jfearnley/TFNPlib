import TFNP.Problems.ReBimatrix
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Verifier

/-! # PTime verifier for the restricted {0,1,2,8} bimatrix game -/

namespace TFNP

def reBimatrix (accuracy : Nat → Rat) : FNPProblem :=
  ⟨ReBimatrix.problem accuracy, ⟨SparseWinLoseBimatrixWSNE.verifierFor (ReBimatrix.WellFormed accuracy)⟩⟩

end TFNP
