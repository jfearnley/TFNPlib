import TFNP.Core.Composition
import TFNP.Data.Polymatrix.NashConversion.Size
import TFNP.Problems.SparseWinLoseBimatrix.NashRecovery
import TFNP.Problems.SparseWinLoseBimatrixWSNE
import TFNP.Reductions.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix.Maps

/-!
# Sparse well-supported equilibrium reduces to sparse approximate Nash equilibrium

Keep the game and replace its tolerance ε by ε²/8. From any accepted
approximate Nash equilibrium, move probability off actions that were
more than ε/2 below a best response. The recovered profile meets the
well-supported condition at the original tolerance.

## References

Batziou, Fearnley, Ghosh and Savani, Lemma 1 and Corollary 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

open PTime.Encoding PTime.TM Polymatrix
open BimatrixNash (Data)
open SparseWinLoseBimatrixWSNE (Instance Answer)

def nashAccuracy (accuracy : Nat → Rat) (n : Nat) : Rat := accuracy n ^ 2 / 8

private theorem tolerance_eq (x : Data) : (buildData x).tolerance.toRat = x.tolerance.toRat ^ 2 / 8 := by
  simp only [buildData, Rational.normalize_toRat, Rational.mulRaw_toRat]
  have eighth : (⟨1, 8⟩ : Rational).toRat = 1 / 8 := by rw [Rational.toRat_eq_div]; norm_num
  rw [eighth]
  ring

def build {accuracy : Nat → Rat} (x : Instance accuracy) :
    SparseWinLoseBimatrix.Instance (nashAccuracy accuracy) :=
  ⟨buildData x.val, by
    refine ⟨⟨x.property.1.1, x.property.1.2.1, Rational.normalize_valid _, ?_⟩, x.property.2⟩
    rw [tolerance_eq, x.property.1.2.2.2]
    rfl⟩

def recover {accuracy : Nat → Rat} (input : Instance accuracy × Answer) : Answer :=
  recoverData (input.1.val, input.2)

private theorem recover_checked {accuracy : Nat → Rat} (positive : ∀ n, 0 < accuracy n)
    (x : Instance accuracy) (p : Answer) (accepted : BimatrixNash.IsSolution (build x) p) :
    SparseWinLoseBimatrixWSNE.IsSolution x (recover (x, p)) := by
  have positiveTol : 0 < x.val.tolerance.toRat := x.property.1.2.2.2.symm ▸ positive _
  have supported := SparseWinLoseBimatrix.convertSolution_supported (build x) p accepted
    x.val.tolerance x.property.1.2.2.1 positiveTol (tolerance_eq x.val)
  have bound : probabilityProfileSize p ≤ BimatrixNash.witnessLimit (build x).val.game :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
  rw [show (build x).val.game = x.val.game from rfl] at bound
  have mixed := (Bool.and_eq_true_iff.mp supported).1
  have size := NashConversion.convertProfile_size_le _ _ _ _ bound mixed
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true size, supported⟩

@[instance_reducible] private def inputEncoding (accuracy : Nat → Rat) :
    BinaryEncoding (Instance accuracy × Answer) where
  encode p := recoveryEncoding.encode (p.1.val, p.2)
  encode_injective x y same := by
    have eq := recoveryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg (fun p : Data × Answer => p.1) eq))
      (congrArg (fun p : Data × Answer => p.2) eq)

private def recoveryInput (accuracy : Nat → Rat) :
    PairInput (SparseWinLoseBimatrixWSNE.problem accuracy).encoding probabilityProfileEncoding :=
  PairInput.ofCanonical (inputEncoding accuracy) (by
    intro x p
    change constructor 0 (Data.binaryEncoding.encode x.val ++
      (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)

private theorem recoveryCertified (accuracy : Nat → Rat) :
    Certified (recoveryInput accuracy).encoding probabilityProfileEncoding (recover (accuracy := accuracy)) := by
  change Certified (inputEncoding accuracy) probabilityProfileEncoding (recover (accuracy := accuracy))
  have raw : @Certificate (Data × Answer) (fun _ => Answer)
      recoveryEncoding (fun _ => probabilityProfileEncoding) recoverData :=
    recoverData_tm_certificate
  exact ⟨retypeCertificate (c := inputEncoding accuracy) (d := probabilityProfileEncoding)
    raw (fun p => (p.1.val, p.2)) (recover (accuracy := accuracy)) (fun _ => rfl) (fun _ => rfl)⟩

end TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

namespace TFNP

open SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

def sparseWinLoseBimatrixWSNEToSparseWinLoseBimatrixReduction
    (accuracy : Nat → Rat) (positive : ∀ n, 0 < accuracy n) :
    Reduction (SparseWinLoseBimatrixWSNE.problem accuracy) (SparseWinLoseBimatrix.problem (nashAccuracy accuracy)) :=
  Reduction.ofCompiled build recover
    ⟨retypeCertificate buildData_tm_certificate Subtype.val build (fun _ => rfl) (fun _ => rfl)⟩
    (recoveryInput accuracy)
    (recoveryCertified accuracy)
    (recover_checked positive)

end TFNP
