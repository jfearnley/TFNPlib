import TFNP.Reductions.LinearFixpointToEndOfLine.SolveIntegerBasis

/-!
# Denominator bound for the executable correction

A common sample denominator multiplied by the selected minor's
determinant is a denominator for every corrected coordinate.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit

theorem solveIntegerRegion_denominator_le (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (width : Nat) (bounded : ∀ i j, (input.matrix i j).natAbs ≤ 2^width)
    (grows : 1 < input.amplification)
    (denominator : input.bandDenominator = 2 * input.amplification^(input.rows.length+1))
    (q : Rational) (present : q ∈ solveIntegerRegion input) :
    q.denominator ≤ (scaleSample input.sample).denominator *
      2^((input.sample.length+width)*input.sample.length) := by
  let sample := scaleSample input.sample
  let nums (k : Fin input.sample.length) :=
    sample.numerators[k.val]'((scaleSample_length input.sample).symm ▸ k.isLt)
  have denPos := scaleSample_den_pos input.sample sampleValid
  have denNZ : (sample.denominator : Int) ≠ 0 := by exact_mod_cast denPos.ne'
  have pointEq : (fun j => Rat.divInt (nums j) sample.denominator) = input.point :=
    funext (scaleSample_correct input.sample sampleValid)
  obtain ⟨band, found, valid, _, _⟩ := integerRecovery_band input grows denominator
  obtain ⟨r, rows, cols, nonzero, _, _, recovered⟩ := solveIntegerRegion_basis input sampleValid rectangular band valid found
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp present
  let j : Fin input.sample.length := ⟨i, solveIntegerRegion_width input ▸ inside⟩
  have divides := basisPoint_common_denominator input.matrix input.rhs nums sample.denominator denNZ
    rows cols nonzero j
  dsimp only at divides
  rw [pointEq, ← recovered] at divides
  have validAnswer := solveIntegerRegion_valid input sampleValid _ present
  have actualDen : (input.recovered j).den = (solveIntegerRegion input)[i].denominator :=
    (Rational.fields_of_valid _ validAnswer).2
  rw [actualDen] at divides
  let basis := input.matrix.submatrix rows cols
  have dvd : (solveIntegerRegion input)[i].denominator ∣ sample.denominator * basis.det.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr divides
  have minorBound := (det_natAbs_le basis (2^width) (fun a b => bounded (rows a) (cols b))).trans
    (determinantBound_le_power r width)
  have rank : r ≤ input.sample.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective cols cols.injective
  have exponent : (r+width)*r ≤ (input.sample.length+width)*input.sample.length :=
    Nat.mul_le_mul (Nat.add_le_add_right rank _) rank
  exact (Nat.le_of_dvd (Nat.mul_pos denPos (Int.natAbs_pos.mpr nonzero)) dvd).trans
    (Nat.mul_le_mul_left _ (minorBound.trans (Nat.pow_le_pow_right (by decide) exponent)))

end TFNP.LinearSystem
