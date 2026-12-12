import TFNP.Core.Composition
import TFNP.Problems.SparseWinLoseBimatrix

/-!
# Sparse win–lose bimatrix equilibrium reduces to ordinary bimatrix equilibrium

Keep both payoff matrices, the tolerance, and the answer unchanged. The
sparse win–lose instance proof entails the ordinary bimatrix instance proof.
-/

namespace TFNP

open PTime.Encoding PTime.TM

private def forgetSparsity {accuracy : Nat → Rat}
    (x : SparseWinLoseBimatrix.Instance accuracy) : BimatrixNash.Instance accuracy :=
  ⟨x.val, x.property.1⟩

def sparseWinLoseBimatrixToBimatrixNashReduction (accuracy : Nat → Rat) :
    Reduction (SparseWinLoseBimatrix.problem accuracy) (BimatrixNash.problem accuracy) where
  map := forgetSparsity
  recover := Prod.snd
  map_certified := ⟨retypeCertificate
    (c := (SparseWinLoseBimatrix.problem accuracy).encoding)
    (d := (BimatrixNash.problem accuracy).encoding)
    (Certificate.identity BimatrixNash.Data.binaryEncoding) Subtype.val forgetSparsity
    (fun _ => rfl) (fun _ => rfl)⟩
  recover_certified := ⟨PairCertificate.second _ _⟩
  correct _ _ accepted := accepted

end TFNP
