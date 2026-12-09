import TFNP.Reductions.LinearFixpointToEndOfLine.SolveDenseRegion
import TFNP.Reductions.LinearFixpointToEndOfLine.RecoveryDenominator

/-! # Denominator size after rational row recovery -/

namespace TFNP.LinearSystem

open RationalCircuit

theorem solveDenseRegion_denominator_le (rows : List DenseConstraint) (sample : List Rational) (width : Nat)
    (sampleValid : ∀ q ∈ sample, q.valid = true)
    (fits : ∀ row ∈ rows, row.coefficients.length = sample.length ∧
      (row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^width ∧ row.rhs.denominator ≤ 2^width) ∧
      ∀ q ∈ row.coefficients, q.valid = true ∧ q.numerator.natAbs ≤ 2^width ∧ q.denominator ≤ 2^width)
    (q : Rational) (present : q ∈ solveDenseRegion rows sample width) :
    q.denominator ≤ (sample.map Rational.denominator).prod *
      2^((sample.length+width*(sample.length+2))*sample.length) := by
  let X := denseRecoveryInput rows sample width
  let intWidth := width*(sample.length+2)
  have each (row : IntegerConstraint) (present : row ∈ X.rows) :
      row.coefficients.length = sample.length ∧ ∀ a ∈ row.coefficients, a.natAbs ≤ 2^intWidth := by
    obtain ⟨dense, inRows, rfl⟩ := List.mem_map.mp present
    obtain ⟨aligned, rhs, coefficients⟩ := fits dense inRows
    obtain ⟨count, coeff, _⟩ := clearRow_bounded dense width coefficients rhs
    refine ⟨count.trans aligned, ?_⟩
    simpa only [aligned, intWidth] using coeff
  have bounds (i : Fin X.rows.length) (j : Fin X.sample.length) :
      (X.matrix i j).natAbs ≤ 2^intWidth := by
    have fit := each X.rows[i.val] (List.getElem_mem i.isLt)
    rw [X.matrix_entry i j (fun row present => (each row present).1)]
    exact fit.2 _ (List.getElem_mem _)
  have rises : 1 < X.amplification := by
    change 2^0 < 2^amplificationExponent sample.length intWidth
    apply Nat.pow_lt_pow_right (by decide)
    unfold amplificationExponent
    omega
  exact solveIntegerRegion_denominator_le X sampleValid (fun row present => (each row present).1)
    intWidth bounds rises rfl q present

end TFNP.LinearSystem
