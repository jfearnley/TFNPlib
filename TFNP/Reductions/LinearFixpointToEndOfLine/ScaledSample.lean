import TFNP.Reductions.LinearFixpointToEndOfLine.ClearRows
import TFNP.Reductions.LinearFixpointToEndOfLine.CramerCorrection

/-!
# Integral residuals at a sampled point

Store the sample as integer numerators over a positive common denominator.
Every residual of an integral row then has the same denominator, so the
correction can keep integer right-hand sides for Cramer's rule.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

structure ScaledSample where
  numerators : List Int
  denominator : Nat
  deriving Repr, PTime.Encoding.BinaryEncoding

def scaleSample (sample : List Rational) : ScaledSample :=
  let den := (sample.map Rational.denominator).prod
  ⟨sample.map (scaleNumerator den), den⟩

@[simp] theorem scaleSample_length (sample : List Rational) :
    (scaleSample sample).numerators.length = sample.length := List.length_map _

theorem scaleSample_den_pos (sample : List Rational) (valid : ∀ q ∈ sample, q.valid = true) :
    0 < (scaleSample sample).denominator := by
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact ((Rational.valid_iff _).mp (valid q hq)).1

theorem scaleSample_correct (sample : List Rational) (valid : ∀ q ∈ sample, q.valid = true)
    (j : Fin sample.length) :
    let scaled := scaleSample sample
    Rat.divInt (scaled.numerators[j.val]'(by change j.val < (scaleSample sample).numerators.length; rw [scaleSample_length]; exact j.isLt)) scaled.denominator =
      sample[j.val].toRat := by
  let q := sample[j.val]
  let d := (scaleSample sample).denominator
  have canon := valid q (List.getElem_mem j.isLt)
  have divides : q.toRat.den ∣ d := by
    rw [(Rational.fields_of_valid _ canon).2]
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨q, List.getElem_mem j.isLt, rfl⟩
  have positive := scaleSample_den_pos sample valid
  have nz : (d : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  change Rat.divInt ((sample.map (scaleNumerator d))[j.val]'(by simp [j.isLt])) d = _
  rw [List.getElem_map, scaleNumerator_eq d q canon, Rat.divInt_eq_div, Int.cast_natCast,
    scaleToInteger_correct d q.toRat divides, mul_comm, mul_div_cancel_right₀ _ nz]

/-- The coefficient dot product uses the common sample denominator only once. -/
def scaledResidual (sample : ScaledSample) (row : IntegerConstraint) : Int :=
  row.rhs * Int.ofNat sample.denominator - (List.zipWith Int.mul row.coefficients sample.numerators).sum

def scaledResiduals (input : ScaledSample × List IntegerConstraint) : List Int :=
  input.2.map (scaledResidual input.1)

theorem scaledResidual_correct (sample : ScaledSample) (row : IntegerConstraint)
    (aligned : row.coefficients.length = sample.numerators.length) (positive : 0 < sample.denominator) :
    let coefficients (j : Fin sample.numerators.length) := row.coefficients[j.val]'(aligned.symm ▸ j.isLt)
    let point (j : Fin sample.numerators.length) := Rat.divInt sample.numerators[j.val] sample.denominator
    Rat.divInt (scaledResidual sample row) sample.denominator = (row.rhs : Rat) - rowValue coefficients point := by
  let coefficients (j : Fin sample.numerators.length) := row.coefficients[j.val]'(aligned.symm ▸ j.isLt)
  let nums (j : Fin sample.numerators.length) := sample.numerators[j.val]
  let den : Int := sample.denominator
  have paired :
      List.zipWith Int.mul row.coefficients sample.numerators = List.ofFn (fun j => coefficients j * nums j) := by
    apply List.ext_getElem
    · simp [List.length_zipWith, aligned]
    · intro i hi hj
      rw [List.getElem_zipWith, List.getElem_ofFn]
      rfl
  change Rat.divInt (row.rhs * den - _) den = _
  rw [paired, List.sum_ofFn]
  symm
  have nonzero : den ≠ 0 := by
    change (sample.denominator : Int) ≠ 0
    exact_mod_cast positive.ne'
  exact residual_eq_divInt coefficients row.rhs nums den nonzero

ptime_compile scaleSample
ptime_compile scaledResiduals

end TFNP.LinearSystem
