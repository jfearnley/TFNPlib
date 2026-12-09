import TFNP.Reductions.LinearFixpointToEndOfLine.DenseRows
import TFNP.Reductions.LinearFixpointToEndOfLine.LinearSystem

/-!
# Integer rows with the same feasible region

Multiply each rational row by the product of its denominators. The
positive scaling preserves the direction of inequalities and makes all
coefficients and constants integral.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit

structure IntegerConstraint where
  comparison : Comparison
  coefficients : List Int
  rhs : Int
  deriving Repr, PTime.Encoding.BinaryEncoding

def commonRowDenominator (row : DenseConstraint) : Nat :=
  row.rhs.denominator * (row.coefficients.map Rational.denominator).prod

def scaleNumerator (den : Nat) (q : Rational) : Int :=
  q.numerator * Int.ofNat (den / q.denominator)

def clearRow (row : DenseConstraint) : IntegerConstraint :=
  let den := commonRowDenominator row
  ⟨row.comparison, row.coefficients.map (scaleNumerator den), scaleNumerator den row.rhs⟩

def clearRows (rows : List DenseConstraint) : List IntegerConstraint := rows.map clearRow

theorem commonRowDenominator_eq (row : DenseConstraint)
    (coefficients : ∀ q ∈ row.coefficients, q.valid = true) (rhs : row.rhs.valid = true) :
    commonRowDenominator row =
      rowDenominator (fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat) row.rhs.toRat := by
  have same : (row.coefficients.map Rational.denominator) =
      List.ofFn (fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat.den) := by
    apply List.ext_getElem
    · simp
    · intro i hmap hofFn
      have inside : i < row.coefficients.length := by simpa only [List.length_map] using hmap
      rw [List.getElem_map, List.getElem_ofFn]
      exact ((Rational.fields_of_valid _ (coefficients _ (List.getElem_mem inside))).2).symm
  rw [commonRowDenominator, rowDenominator, (Rational.fields_of_valid _ rhs).2, same, List.prod_ofFn]

theorem scaleNumerator_eq (den : Nat) (q : Rational) (valid : q.valid = true) :
    scaleNumerator den q = scaleToInteger den q.toRat := by
  obtain ⟨num, denom⟩ := Rational.fields_of_valid q valid
  rw [scaleNumerator, scaleToInteger, num, denom]

theorem clearRow_coefficients_eq (row : DenseConstraint)
    (coefficients : ∀ q ∈ row.coefficients, q.valid = true) (rhs : row.rhs.valid = true)
    (j : Fin row.coefficients.length) :
    let den := rowDenominator (fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat) row.rhs.toRat
    ((clearRow row).coefficients[j.val]'(by simpa only [clearRow, List.length_map] using j.isLt)) =
      scaleToInteger den row.coefficients[j.val].toRat := by
  simp only [clearRow, List.getElem_map]
  rw [scaleNumerator_eq _ _ (coefficients _ (List.getElem_mem j.isLt)), commonRowDenominator_eq row coefficients rhs]

theorem clearRow_rhs_eq (row : DenseConstraint)
    (coefficients : ∀ q ∈ row.coefficients, q.valid = true) (rhs : row.rhs.valid = true) :
    (clearRow row).rhs =
      scaleToInteger (rowDenominator (fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat)
        row.rhs.toRat) row.rhs.toRat := by
  simp only [clearRow]
  rw [scaleNumerator_eq _ _ rhs, commonRowDenominator_eq row coefficients rhs]

/-- A width bound on the rational fields bounds each integral coefficient
and constant after clearing the row. -/
theorem clearRow_bounded (row : DenseConstraint) (width : Nat)
    (coefficients : ∀ q ∈ row.coefficients, q.valid = true ∧
      q.numerator.natAbs ≤ 2^width ∧ q.denominator ≤ 2^width)
    (rhs : row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^width ∧ row.rhs.denominator ≤ 2^width) :
    (clearRow row).coefficients.length = row.coefficients.length ∧
      (∀ a ∈ (clearRow row).coefficients, a.natAbs ≤ 2^(width * (row.coefficients.length + 2))) ∧
      (clearRow row).rhs.natAbs ≤ 2^(width * (row.coefficients.length + 2)) := by
  let A := fun i : Fin row.coefficients.length => row.coefficients[i.val].toRat
  have valid (q : Rational) (mem : q ∈ row.coefficients) := (coefficients q mem).1
  have den (j : Fin row.coefficients.length) : (A j).den ≤ 2^width := by
    have h := coefficients _ (List.getElem_mem j.isLt)
    change row.coefficients[j.val].toRat.den ≤ _
    rw [(Rational.fields_of_valid _ h.1).2]
    exact h.2.2
  have rhsDen : row.rhs.toRat.den ≤ 2^width := by
    rw [(Rational.fields_of_valid _ rhs.1).2]
    exact rhs.2.2
  have shape : (clearRow row).coefficients.length = row.coefficients.length := List.length_map _
  refine ⟨shape, ?_, ?_⟩
  · intro a mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    let k : Fin row.coefficients.length := ⟨j, shape ▸ hj⟩
    have eq := clearRow_coefficients_eq row valid rhs.1 k
    change (clearRow row).coefficients[j] = _ at eq
    rw [eq]
    apply scaledEntry_le_power A row.rhs.toRat (A k) width den rhsDen
    have h := coefficients _ (List.getElem_mem k.isLt)
    change row.coefficients[k.val].toRat.num.natAbs ≤ _
    rw [(Rational.fields_of_valid _ h.1).1]
    exact h.2.1
  · rw [clearRow_rhs_eq row valid rhs.1]
    apply scaledEntry_le_power A row.rhs.toRat row.rhs.toRat width den rhsDen
    rw [(Rational.fields_of_valid _ rhs.1).1]
    exact rhs.2.1

ptime_compile clearRows

end TFNP.LinearSystem
