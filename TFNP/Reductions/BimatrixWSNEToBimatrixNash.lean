import TFNP.Problems.BimatrixWSNE.NashRecovery
import TFNP.Reductions.BimatrixWSNEToBimatrixNash.Maps

/-!
# Well-supported bimatrix equilibrium reduces to approximate Nash equilibrium

The instance map changes ε to ε²/8 and keeps both payoff matrices.
Recovery reallocates mass from actions more than ε/2 below a best
response. The same certified maps apply to additional game restrictions.

## References

Batziou, Fearnley, Ghosh and Savani, Lemma 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2).
-/

namespace TFNP.BimatrixWSNEToBimatrixNash

open PTime.Encoding PTime.TM Polymatrix
open BimatrixNash (Data)
open BimatrixWSNE (Answer UnitPayoffs)

def nashAccuracy (accuracy : Nat → Rat) (n : Nat) : Rat := accuracy n ^ 2 / 8

private theorem tolerance_eq (x : Data) : (buildData x).tolerance.toRat = x.tolerance.toRat ^ 2 / 8 := by
  simp only [buildData, Rational.normalize_toRat, Rational.mulRaw_toRat]
  have eighth : (⟨1, 8⟩ : Rational).toRat = 1 / 8 := by rw [Rational.toRat_eq_div]; norm_num
  rw [eighth]
  ring

private theorem build_wellFormed {accuracy : Nat → Rat} {x : Data}
    (wellFormed : BimatrixNash.WellFormed accuracy x) :
    BimatrixNash.WellFormed (nashAccuracy accuracy) (buildData x) := by
  refine ⟨wellFormed.1, wellFormed.2.1, Rational.normalize_valid _, ?_⟩
  rw [tolerance_eq, wellFormed.2.2.2]
  rfl

private def recover {admissible : Data → Prop} (input : {x : Data // admissible x} × Answer) : Answer :=
  recoverData (input.1.val, input.2)

@[instance_reducible] private def inputEncoding (admissible : Data → Prop) :
    BinaryEncoding ({x : Data // admissible x} × Answer) where
  encode p := recoveryEncoding.encode (p.1.val, p.2)
  encode_injective x y same := by
    have eq := recoveryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg (fun p : Data × Answer => p.1) eq))
      (congrArg (fun p : Data × Answer => p.2) eq)

private def recoveryInput (admissible : Data → Prop) :
    PairInput (BimatrixWSNE.problemFor admissible).encoding probabilityProfileEncoding :=
  PairInput.ofCanonical (inputEncoding admissible) (by
    intro x p
    change constructor 0 (Data.binaryEncoding.encode x.val ++
      (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)

private theorem recoveryCertified (admissible : Data → Prop) :
    Certified (recoveryInput admissible).encoding probabilityProfileEncoding (recover (admissible := admissible)) := by
  change Certified (inputEncoding admissible) probabilityProfileEncoding (recover (admissible := admissible))
  have raw : @Certificate (Data × Answer) (fun _ => Answer)
      recoveryEncoding (fun _ => probabilityProfileEncoding) recoverData :=
    recoverData_tm_certificate
  exact ⟨retypeCertificate (c := inputEncoding admissible) (d := probabilityProfileEncoding)
    raw (fun p => (p.1.val, p.2)) (recover (admissible := admissible)) (fun _ => rfl) (fun _ => rfl)⟩

/-- Use the same tolerance change and recovery for any restriction that
ensures unit-interval payoffs. The target may retain the restriction. -/
def reductionFor (accuracy : Nat → Rat) (positive : ∀ n, 0 < accuracy n)
    {invariant : Game → Prop} {target : Data → Prop}
    (unit : ∀ g, BimatrixNash.IsBimatrix g → invariant g → UnitPayoffs g)
    (target_ok : ∀ x, BimatrixNash.WellFormed (nashAccuracy accuracy) x → invariant x.game → target x) :
    Reduction (BimatrixWSNE.problemFor (fun x => BimatrixNash.WellFormed accuracy x ∧ invariant x.game))
      (BimatrixNash.problemFor target) :=
  let build := fun (x : {x : Data // BimatrixNash.WellFormed accuracy x ∧ invariant x.game}) =>
    (⟨buildData x.val, target_ok _ (build_wellFormed x.property.1) x.property.2⟩ : {x : Data // target x})
  Reduction.ofCompiled build recover
    ⟨retypeCertificate buildData_tm_certificate Subtype.val build (fun _ => rfl) (fun _ => rfl)⟩
    (recoveryInput _)
    (recoveryCertified _)
    (by
      intro x p accepted
      have wellFormed := x.property.1
      have εPositive : 0 < x.val.tolerance.toRat := wellFormed.2.2.2.symm ▸ positive _
      exact BimatrixWSNE.convertSolution_checked (buildData x.val) p (build_wellFormed wellFormed)
        (unit x.val.game wellFormed.2.1 x.property.2) accepted x.val.tolerance wellFormed.2.2.1
        εPositive (tolerance_eq x.val))

end TFNP.BimatrixWSNEToBimatrixNash

namespace TFNP

open BimatrixWSNEToBimatrixNash (nashAccuracy reductionFor)

def bimatrixWSNEToBimatrixNashReduction (accuracy : Nat → Rat) (positive : ∀ n, 0 < accuracy n) :
    Reduction (BimatrixWSNE.problem accuracy) (BimatrixNash.problem (nashAccuracy accuracy)) :=
  reductionFor accuracy positive (fun _ _ bounded => bounded) (fun _ wellFormed _ => wellFormed)

end TFNP
