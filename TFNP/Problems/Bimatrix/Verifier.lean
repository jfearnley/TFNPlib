import TFNP.Problems.Bimatrix
import TFNP.Problems.PolymatrixWSNE.Verifier

/-! # PTime verifier for exact bimatrix equilibrium -/

namespace TFNP

def bimatrix : FNPProblem :=
  ⟨Bimatrix.problem, ⟨PolymatrixWSNE.verifierFor Bimatrix.WellFormed Rational.zero⟩⟩

end TFNP
