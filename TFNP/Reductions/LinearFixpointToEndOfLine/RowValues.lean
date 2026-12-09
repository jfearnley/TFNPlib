import TFNP.Reductions.LinearFixpointToEndOfLine.SolveIntegerBasis

/-!
# Evaluating cleared rows on lists

Multiplying by the common denominator preserves row values after
positive scaling. The same correspondence is used for residuals
at the sample and for exact inequalities at the recovered point.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit

def IntegerConstraint.value (row : IntegerConstraint) (point : List Rat) : Rat :=
  ((row.coefficients.zip point).map fun (q,x) => (q : Rat)*x).sum

theorem IntegerConstraint.value_ofFn (row : IntegerConstraint) (point : Fin row.coefficients.length → Rat) :
    row.value (List.ofFn point) = ∑ j : Fin row.coefficients.length, ((row.coefficients[j.val] : Int) : Rat) * point j := by
  have zipped : (row.coefficients.zip (List.ofFn point)).map (fun (q,x) => (q : Rat)*x) =
      List.ofFn (fun j : Fin row.coefficients.length => (row.coefficients[j.val] : Rat) * point j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [IntegerConstraint.value, zipped, List.sum_ofFn]

theorem DenseConstraint.value_ofFn (row : DenseConstraint) (point : Fin row.coefficients.length → Rat) :
    row.value (List.ofFn point) = ∑ j, row.coefficients[j.val].toRat * point j := by
  have zipped : (row.coefficients.zip (List.ofFn point)).map (fun (q,x) => q.toRat*x) =
      List.ofFn (fun j : Fin row.coefficients.length => row.coefficients[j.val].toRat * point j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [DenseConstraint.value, zipped, List.sum_ofFn]

theorem commonRowDenominator_pos (row : DenseConstraint) (rhs : row.rhs.valid = true)
    (valid : ∀ q ∈ row.coefficients, q.valid = true) : 0 < commonRowDenominator row := by
  rw [commonRowDenominator_eq row valid rhs]
  exact rowDenominator_pos _ _

theorem commonRowDenominator_le (row : DenseConstraint) (width : Nat)
    (rhs : row.rhs.valid = true ∧ row.rhs.denominator ≤ 2^width)
    (valid : ∀ q ∈ row.coefficients, q.valid = true ∧ q.denominator ≤ 2^width) :
    commonRowDenominator row ≤ 2^(width * (row.coefficients.length+1)) := by
  rw [commonRowDenominator_eq row (fun q h => (valid q h).1) rhs.1, pow_mul]
  apply rowDenominator_le _ _ width
  · intro j
    rw [(Rational.fields_of_valid _ (valid _ (List.getElem_mem j.isLt)).1).2]
    exact (valid _ (List.getElem_mem j.isLt)).2
  · rw [(Rational.fields_of_valid _ rhs.1).2]
    exact rhs.2

theorem clearRow_rhs_scale (row : DenseConstraint) (rhs : row.rhs.valid = true)
    (valid : ∀ q ∈ row.coefficients, q.valid = true) :
    ((clearRow row).rhs : Rat) = (commonRowDenominator row : Rat) * row.rhs.toRat := by
  rw [clearRow_rhs_eq row valid rhs, commonRowDenominator_eq row valid rhs]
  apply scaleToInteger_correct
  exact dvd_mul_right .. 

theorem clearRow_value_scale (row : DenseConstraint) (point : List Rat) (width : point.length = row.coefficients.length)
    (rhs : row.rhs.valid = true) (valid : ∀ q ∈ row.coefficients, q.valid = true) :
    (clearRow row).value point = (commonRowDenominator row : Rat) * row.value point := by
  let scaled := clearRow row
  have len : scaled.coefficients.length = row.coefficients.length := List.length_map _
  let e : Fin scaled.coefficients.length ≃ Fin row.coefficients.length := finCongr len
  let p (j : Fin row.coefficients.length) := point[j.val]'(width.symm ▸ j.isLt)
  have sampleEq : List.ofFn p = point := by
    apply List.ext_getElem
    · simp [width]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  have scaledEq : List.ofFn (p ∘ e) = point := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, len, width]
    · intro i hi hj
      simp only [List.getElem_ofFn, Function.comp_apply]
      rfl
  calc
    scaled.value point = ∑ j : Fin scaled.coefficients.length, (scaled.coefficients[j.val] : Rat) * p (e j) := by
      rw [← scaledEq, IntegerConstraint.value_ofFn]
      apply Finset.sum_congr rfl
      intro j _
      rfl
    _ = ∑ j : Fin row.coefficients.length, (scaled.coefficients[(e.symm j).val] : Rat) * p j := by
      refine Fintype.sum_equiv e _ _ ?_
      intro j
      rfl
    _ = ∑ j : Fin row.coefficients.length, (commonRowDenominator row : Rat) *
          (row.coefficients[j.val].toRat * p j) := by
      apply Finset.sum_congr rfl
      intro j _
      have entry := clearRow_coefficients_eq row valid rhs j
      let d := rowDenominator (fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat) row.rhs.toRat
      change scaled.coefficients[(e.symm j).val] = scaleToInteger d row.coefficients[j.val].toRat at entry
      rw [entry, scaleToInteger_correct, commonRowDenominator_eq row valid rhs, mul_assoc]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
    _ = (commonRowDenominator row : Rat) * row.value point := by
      rw [← Finset.mul_sum, ← DenseConstraint.value_ofFn, sampleEq]

theorem IntegerRecoveryInput.rowValue_eq_list (input : IntegerRecoveryInput)
    (point : Fin input.sample.length → Rat) (i : Fin input.rows.length)
    (width : input.rows[i.val].coefficients.length = input.sample.length) :
    rowValue (input.matrix i) point = input.rows[i.val].value (List.ofFn point) := by
  let row := input.rows[i.val]
  let e : Fin input.sample.length ≃ Fin row.coefficients.length := finCongr width.symm
  have sample : List.ofFn (point ∘ e.symm) = List.ofFn point := by
    apply List.ext_getElem
    · simp [row, width]
    · intro j hj hk
      simp only [List.getElem_ofFn, Function.comp_apply]
      rfl
  rw [← sample, IntegerConstraint.value_ofFn, rowValue]
  apply Fintype.sum_equiv e
  intro j
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  change ((tableEntry (input.rows.map IntegerConstraint.coefficients) i.val j.val : Int) : Rat) * point j = _
  unfold tableEntry
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
  have valueIndex : j.val < row.coefficients.length := width.symm ▸ j.isLt
  change ((row.coefficients[j.val]?.getD 0 : Int) : Rat)*point j = _
  rw [List.getElem?_eq_getElem valueIndex, Option.getD_some]
  rfl

end TFNP.LinearSystem
