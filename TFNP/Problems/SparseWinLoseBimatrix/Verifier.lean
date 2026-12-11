import TFNP.Problems.BimatrixNash.Verifier
import TFNP.Problems.SparseWinLoseBimatrix

/-! # PTime verifier for approximate sparse win–lose equilibria -/

namespace TFNP

def sparseWinLoseBimatrix (accuracy : Nat → Rat) : FNPProblem :=
  ⟨SparseWinLoseBimatrix.problem accuracy,
    ⟨BimatrixNash.verifierFor (SparseWinLoseBimatrix.WellFormed accuracy)⟩⟩

end TFNP
