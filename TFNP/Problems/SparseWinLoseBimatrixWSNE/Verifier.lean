import TFNP.Problems.BimatrixWSNE.Verifier
import TFNP.Problems.SparseWinLoseBimatrixWSNE

/-! # PTime verifier for well-supported sparse win–lose equilibria -/

namespace TFNP.SparseWinLoseBimatrixWSNE

export BimatrixWSNE (verifierFor)

def verifier (accuracy : Nat → Rat) : Verifier (problem accuracy) :=
  BimatrixWSNE.verifierFor (SparseWinLoseBimatrix.WellFormed accuracy)

end TFNP.SparseWinLoseBimatrixWSNE

namespace TFNP

def sparseWinLoseBimatrixWSNE (accuracy : Nat → Rat) : FNPProblem :=
  ⟨SparseWinLoseBimatrixWSNE.problem accuracy, ⟨SparseWinLoseBimatrixWSNE.verifier accuracy⟩⟩

end TFNP
