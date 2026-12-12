import TFNP.Problems.BimatrixWSNE
import TFNP.Problems.SparseWinLoseBimatrix

/-! # Well-supported equilibrium in 3-sparse win–lose bimatrix games -/

namespace TFNP.SparseWinLoseBimatrixWSNE

export BimatrixWSNE (check witnessLimit witnessLimit_le problemFor)

abbrev Instance := SparseWinLoseBimatrix.Instance
abbrev Answer := BimatrixWSNE.Answer

abbrev IsSolution {accuracy : Nat → Rat} (x : Instance accuracy) (p : Answer) : Prop :=
  BimatrixWSNE.IsSolution x p

def problem (accuracy : Nat → Rat) : Problem :=
  BimatrixWSNE.problemFor (SparseWinLoseBimatrix.WellFormed accuracy)

end TFNP.SparseWinLoseBimatrixWSNE
