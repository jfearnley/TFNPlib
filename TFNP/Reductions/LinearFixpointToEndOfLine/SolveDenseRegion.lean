import TFNP.Reductions.LinearFixpointToEndOfLine.RowValues
import TFNP.Reductions.LinearFixpointToEndOfLine.RationalFeasibility

/-!
# Executable recovery for rational regions

Clear the rows, choose the theoretically sufficient band parameters,
and run the integer solver. Positive row scaling restores the original
inequalities and preserves exact equality.
-/

namespace TFNP.RationalCircuit


def DenseConstraint.Holds (row : DenseConstraint) (point : List Rat) : Prop :=
  match row.comparison with
  | .equal => row.value point = row.rhs.toRat
  | .atMost => row.value point ≤ row.rhs.toRat

def DenseConstraint.Approximate (row : DenseConstraint) (point : List Rat) (tol : Rat) : Prop :=
  match row.comparison with
  | .equal => |row.rhs.toRat - row.value point| ≤ tol
  | .atMost => row.value point ≤ row.rhs.toRat

end TFNP.RationalCircuit

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit

def denseRecoveryInput (rows : List DenseConstraint) (point : List Rational) (fieldWidth : Nat) :
    IntegerRecoveryInput :=
  let scaled := clearRows rows
  let width := fieldWidth * (point.length + 2)
  let factor := 2^amplificationExponent point.length width
  ⟨scaled, point, factor, 2 * factor^(scaled.length+1)⟩

def solveDenseRegion (rows : List DenseConstraint) (point : List Rational) (fieldWidth : Nat) : List Rational :=
  solveIntegerRegion (denseRecoveryInput rows point fieldWidth)

@[simp] theorem solveDenseRegion_length (rows : List DenseConstraint) (point : List Rational) (fieldWidth : Nat) :
    (solveDenseRegion rows point fieldWidth).length = point.length :=
  solveIntegerRegion_width _

theorem solveDenseRegion_holds (rows : List DenseConstraint) (sample : List Rational) (width : Nat)
    (sampleValid : ∀ q ∈ sample, q.valid = true)
    (fits : ∀ row ∈ rows, row.coefficients.length = sample.length ∧
      (row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^width ∧ row.rhs.denominator ≤ 2^width) ∧
      ∀ q ∈ row.coefficients, q.valid = true ∧ q.numerator.natAbs ≤ 2^width ∧ q.denominator ≤ 2^width)
    (approximate : ∀ row ∈ rows, row.Approximate (sample.map Rational.toRat)
      (rationalSampleTolerance rows.length sample.length width)) :
    ∀ row ∈ rows, row.Holds ((solveDenseRegion rows sample width).map Rational.toRat) := by
  let input := denseRecoveryInput rows sample width
  let intWidth := width * (sample.length+2)
  let tol := sampleTolerance rows.length sample.length intWidth
  have rowCount : input.rows.length = rows.length := List.length_map _
  have rowAt (i : Fin input.rows.length) :
      input.rows[i.val] = clearRow (rows[i.val]'(rowCount ▸ i.isLt)) := List.getElem_map ..
  have each (row : IntegerConstraint) (present : row ∈ input.rows) :
      row.coefficients.length = sample.length ∧ ∀ a ∈ row.coefficients, a.natAbs ≤ 2^intWidth := by
    obtain ⟨dense, inRows, rfl⟩ := List.mem_map.mp present
    obtain ⟨aligned, rhs, coefficients⟩ := fits dense inRows
    obtain ⟨count, coeff, _⟩ := clearRow_bounded dense width coefficients rhs
    refine ⟨count.trans aligned, ?_⟩
    simpa only [aligned, intWidth] using coeff
  have bounds (i : Fin input.rows.length) (j : Fin input.sample.length) :
      (input.matrix i j).natAbs ≤ 2^intWidth := by
    have fit := each input.rows[i.val] (List.getElem_mem i.isLt)
    rw [input.matrix_entry i j (fun row present => (each row present).1)]
    exact fit.2 _ (List.getElem_mem _)
  let equations (i : Fin input.rows.length) := input.rows[i.val].comparison = .equal
  have eqKind (i : Fin input.rows.length) :
      equations i ↔ (rows[i.val]'(rowCount ▸ i.isLt)).comparison = .equal := by
    change input.rows[i.val].comparison = _ ↔ _
    rw [rowAt]
    rfl
  have sampleList : List.ofFn input.point = sample.map Rational.toRat := List.ofFn_getElem_eq_map _ _
  have recoveredList : List.ofFn input.recovered = (solveDenseRegion rows sample width).map Rational.toRat := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, solveDenseRegion_length]
      rfl
    · intro j hj hk
      simp only [List.getElem_ofFn, List.getElem_map, IntegerRecoveryInput.recovered, solveDenseRegion]
      rfl
  have valueScale (i : Fin input.rows.length) (point : Fin input.sample.length → Rat) :
      let row := rows[i.val]'(rowCount ▸ i.isLt)
      rowValue (input.matrix i) point =
        (commonRowDenominator row : Rat) * row.value (List.ofFn point) := by
    let row := rows[i.val]'(rowCount ▸ i.isLt)
    obtain ⟨aligned, rhs, coefficients⟩ := fits row (List.getElem_mem _)
    rw [input.rowValue_eq_list point i ((each _ (List.getElem_mem i.isLt)).1), rowAt]
    exact clearRow_value_scale row (List.ofFn point) (by rw [List.length_ofFn,aligned]; rfl)
      rhs.1 (fun q present => (coefficients q present).1)
  have rhsScale (i : Fin input.rows.length) :
      let row := rows[i.val]'(rowCount ▸ i.isLt)
      (input.rhs i : Rat) = (commonRowDenominator row : Rat) * row.rhs.toRat := by
    let row := rows[i.val]'(rowCount ▸ i.isLt)
    obtain ⟨_, rhs, coefficients⟩ := fits row (List.getElem_mem _)
    rw [IntegerRecoveryInput.rhs, rowAt]
    exact clearRow_rhs_scale row rhs.1 (fun q present => (coefficients q present).1)
  have denPos (i : Fin input.rows.length) : (0 : Rat) < commonRowDenominator (rows[i.val]'(rowCount ▸ i.isLt)) := by
    let row := rows[i.val]'(rowCount ▸ i.isLt)
    obtain ⟨_, rhs, coefficients⟩ := fits row (List.getElem_mem _)
    exact_mod_cast commonRowDenominator_pos row rhs.1 (fun q present => (coefficients q present).1)
  have approxInt (i : Fin input.rows.length) (asEq : equations i) :
      |(input.rhs i : Rat) - rowValue (input.matrix i) input.point| ≤
        sampleTolerance input.rows.length input.sample.length intWidth := by
    let row := rows[i.val]'(rowCount ▸ i.isLt)
    have present : row ∈ rows := List.getElem_mem _
    obtain ⟨aligned, rhs, coefficients⟩ := fits row present
    have tolAccept : |row.rhs.toRat - row.value (sample.map Rational.toRat)| ≤
        rationalSampleTolerance rows.length sample.length width := by
      have h := approximate row present
      rw [DenseConstraint.Approximate, (eqKind i).mp asEq] at h
      exact h
    have dBound : (commonRowDenominator row : Rat) ≤ (2 : Rat)^(width*(sample.length+1)) := by
      have h := commonRowDenominator_le row width ⟨rhs.1,rhs.2.2⟩
        (fun q hq => ⟨(coefficients q hq).1,(coefficients q hq).2.2⟩)
      rw [aligned] at h
      exact_mod_cast h
    have eqTol : sampleTolerance input.rows.length input.sample.length intWidth = tol := by
      rw [rowCount]
      rfl
    rw [rhsScale, valueScale, sampleList, ← mul_sub, abs_mul, abs_of_pos (denPos i), eqTol]
    calc
      _ ≤ (2 : Rat)^(width*(sample.length+1)) * rationalSampleTolerance rows.length sample.length width :=
        mul_le_mul dBound tolAccept (abs_nonneg _) (by positivity)
      _ = tol := by
        unfold rationalSampleTolerance tol intWidth
        rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (by decide : (2 : Rat) ≠ 0))]
  have feasibleInt (i : Fin input.rows.length) (asLe : ¬ equations i) :
      rowValue (input.matrix i) input.point ≤ input.rhs i := by
    let row := rows[i.val]'(rowCount ▸ i.isLt)
    have h := approximate row (List.getElem_mem _)
    have weaker : row.comparison = .atMost := by
      cases hEq : row.comparison
      · exact False.elim (asLe ((eqKind i).mpr hEq))
      · rfl
    rw [DenseConstraint.Approximate, weaker] at h
    rw [valueScale, rhsScale, sampleList]
    exact mul_le_mul_of_nonneg_left h (denPos i).le
  have result := solveIntegerRegion_feasible input sampleValid (fun row present => (each row present).1)
    equations intWidth bounds rfl rfl approxInt feasibleInt
  intro row member
  obtain ⟨j,jBound,same⟩ := List.mem_iff_getElem.mp member
  let i : Fin input.rows.length := ⟨j,rowCount.symm ▸ jBound⟩
  change rows[i.val]'(rowCount ▸ i.isLt) = row at same
  cases relation : row.comparison
  · have isEq := (eqKind i).mpr (same.symm ▸ relation)
    have hold := result.2 i isEq
    rw [valueScale, rhsScale, recoveredList, same] at hold
    rw [DenseConstraint.Holds, relation]
    exact mul_left_cancel₀ (same ▸ (denPos i).ne') hold
  · have hold := result.1 i
    rw [valueScale, rhsScale, recoveredList, same] at hold
    rw [DenseConstraint.Holds, relation]
    exact (mul_le_mul_iff_right₀ (same ▸ denPos i)).mp hold

end TFNP.LinearSystem
