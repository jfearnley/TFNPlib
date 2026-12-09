import TFNP.Reductions.LinearFixpointToEndOfLine.CramerDriver
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth
import TFNP.Reductions.LinearFixpointToEndOfLine.GenerateBands
import TFNP.Reductions.LinearFixpointToEndOfLine.Feasibility
import TFNP.Reductions.LinearFixpointToEndOfLine.PivotFold
import TFNP.Reductions.LinearFixpointToEndOfLine.TightRows

/-!
# Recovering an exact point of an integer region

Scale the sample once, find an empty slack band, choose independent
nearby rows, and evaluate the determinant correction.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit
open LinearFixpoint (SlackBand generateBands firstEmptyBand generatedBand_found)

structure IntegerRecoveryInput where
  rows : List IntegerConstraint
  sample : List Rational
  amplification : Nat
  bandDenominator : Nat
  deriving Repr, PTime.Encoding.BinaryEncoding

/-- Recover with the supplied positive band parameters. The fallback
retains the sample if the supplied bands do not contain an empty band. -/
def solveIntegerRegion (input : IntegerRecoveryInput) : List Rational :=
  let sample := scaleSample input.sample
  let residuals := scaledResiduals (sample, input.rows)
  let bands := generateBands (input.amplification, input.bandDenominator, input.rows.map fun _ => ())
  match firstEmptyBand (residualRationals (sample.denominator, residuals), bands) with
  | none => input.sample
  | some band =>
    let active := tightRows (sample.denominator, residuals, band.lower)
    let columns := input.sample.map fun _ => ()
    let matrix := input.rows.map IntegerConstraint.coefficients
    let modulus := determinantModulus (columns, matrix, residuals)
    let pivots := selectPivotsFold (modulus, matrix, active, columns)
    let solved := computeCramerData (modulus, matrix, pivots, residuals)
    applyCorrections (sample, solved.1, solved.2)

theorem solveIntegerRegion_width (input : IntegerRecoveryInput) :
    (solveIntegerRegion input).length = input.sample.length := by
  unfold solveIntegerRegion
  dsimp only
  split
  · rfl
  · rw [applyCorrections_length, scaleSample_length]

def IntegerRecoveryInput.matrix (input : IntegerRecoveryInput) : Matrix
    (Fin input.rows.length) (Fin input.sample.length) Int :=
  Matrix.of (fun i j => tableEntry (input.rows.map IntegerConstraint.coefficients) i.val j.val)

def IntegerRecoveryInput.rhs (input : IntegerRecoveryInput) (i : Fin input.rows.length) : Int :=
  input.rows[i.val].rhs

def IntegerRecoveryInput.point (input : IntegerRecoveryInput) (j : Fin input.sample.length) : Rat :=
  input.sample[j.val].toRat

theorem IntegerRecoveryInput.matrix_entry (input : IntegerRecoveryInput) (i : Fin input.rows.length)
    (j : Fin input.sample.length)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length) :
    input.matrix i j = input.rows[i.val].coefficients[j.val]'(by
      have same := rectangular input.rows[i.val] (List.getElem_mem i.isLt)
      exact same.symm ▸ j.isLt) := by
  have hi := i.isLt
  have hj : j.val < input.rows[i.val].coefficients.length :=
    (rectangular _ (List.getElem_mem i.isLt)).symm ▸ j.isLt
  simp only [IntegerRecoveryInput.matrix, Matrix.of_apply, tableEntry, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hj]

private theorem residual_list_length (input : IntegerRecoveryInput) :
    (scaledResiduals (scaleSample input.sample, input.rows)).length = input.rows.length := List.length_map _

theorem integerRecovery_residual (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (i : Fin input.rows.length) :
    let sampled := scaleSample input.sample
    let residual := (scaledResiduals (sampled, input.rows))[i.val]'((residual_list_length input).symm ▸ i.isLt)
    Rat.divInt residual sampled.denominator = (input.rhs i : Rat) - rowValue (input.matrix i) input.point := by
  let sample := scaleSample input.sample
  let row := input.rows[i.val]
  have aligned : row.coefficients.length = sample.numerators.length :=
    (rectangular _ (List.getElem_mem i.isLt)).trans (scaleSample_length input.sample).symm
  have equality := scaledResidual_correct sample row aligned (scaleSample_den_pos input.sample sampleValid)
  have num : (scaledResiduals (sample, input.rows))[i.val]'((residual_list_length input).symm ▸ i.isLt) =
      scaledResidual sample row := List.getElem_map ..
  change Rat.divInt ((scaledResiduals (sample, input.rows))[i.val]'((residual_list_length input).symm ▸ i.isLt))
      sample.denominator = _
  rw [num, equality]
  change (input.rhs i : Rat) - _ = _
  congr 1
  simp only [rowValue]
  apply Finset.sum_nbij' (fun j => j.cast (scaleSample_length input.sample)) (fun j => j.cast (scaleSample_length input.sample).symm)
  · intro j _
    exact Finset.mem_univ _
  · intro j _
    exact Finset.mem_univ _
  · intro j _
    apply Fin.ext
    rfl
  · intro j _
    apply Fin.ext
    rfl
  · intro j _
    let k := j.cast (scaleSample_length input.sample)
    have scaled := scaleSample_correct input.sample sampleValid k
    change (row.coefficients[j.val]'(aligned.symm ▸ j.isLt) : Rat) *
        Rat.divInt (sample.numerators[j.val]) sample.denominator =
      (input.matrix i k : Rat) * input.point k
    rw [input.matrix_entry i k rectangular]
    exact congrArg (fun x : Rat => (row.coefficients[j.val] : Rat) * x) scaled

theorem integerRecovery_active (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (threshold : Rational) (positive : 0 < threshold.denominator) (i : Fin input.rows.length) :
    let sampled := scaleSample input.sample
    let residuals := scaledResiduals (sampled, input.rows)
    i.val ∈ tightRows (sampled.denominator, residuals, threshold) ↔
      |(input.rhs i : Rat) - rowValue (input.matrix i) input.point| ≤ threshold.toRat := by
  dsimp only
  rw [tightRows_mem _ _ _ (scaleSample_den_pos input.sample sampleValid) positive]
  have expected := integerRecovery_residual input sampleValid rectangular i
  constructor
  · rintro ⟨hi, close⟩
    exact expected ▸ close
  · intro close
    refine ⟨(residual_list_length input).symm ▸ i.isLt, ?_⟩
    rw [expected]
    exact close

theorem integerRecovery_band (input : IntegerRecoveryInput)
    (grows : 1 < input.amplification) (denominator : input.bandDenominator =
      2 * input.amplification^(input.rows.length+1)) :
    let sample := scaleSample input.sample
    let residuals := scaledResiduals (sample, input.rows)
    let slacks := residualRationals (sample.denominator, residuals)
    let bands := generateBands (input.amplification, input.bandDenominator, input.rows.map fun _ => ())
    let tol := (1 : Rat) / (2 * (input.amplification : Rat)^(input.rows.length+1))
    ∃ band, firstEmptyBand (slacks, bands) = some band ∧ band.lower.valid = true ∧
      (∃ k ≤ input.rows.length, band.lower.toRat = tol * (input.amplification : Rat)^k ∧
        band.upper.toRat = tol * (input.amplification : Rat)^(k+1)) ∧
      ∀ s ∈ slacks, s.toRat ≤ band.lower.toRat ∨ band.upper.toRat < s.toRat := by
  let sample := scaleSample input.sample
  let residuals := scaledResiduals (sample, input.rows)
  let slacks := residualRationals (sample.denominator, residuals)
  let ticks := input.rows.map fun _ => ()
  have ticksWidth : ticks.length = input.rows.length := List.length_map _
  have slacksWidth : slacks.length = input.rows.length := by
    change (residualRationals (sample.denominator, residuals)).length = input.rows.length
    rw [show (residualRationals (sample.denominator, residuals)).length = residuals.length from List.length_map _]
    exact residual_list_length input
  have valid : ∀ s ∈ slacks, s.valid = true := residualRationals_valid sample.denominator residuals
  obtain ⟨band, found, power, separates⟩ := generatedBand_found input.amplification 2 ticks slacks
    (ticksWidth.trans slacksWidth.symm) grows (by decide) valid
  have listLength : (generateBands (input.amplification, 2 * input.amplification^(ticks.length+1), ticks)).length =
      ticks.length+1 := LinearFixpoint.generateBands_length ..
  let generated := generateBands (input.amplification, 2 * input.amplification^(ticks.length+1), ticks)
  have eachValid (q : SlackBand) (hq : q ∈ generated) : q.lower.valid = true ∧ q.upper.valid = true := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have values := LinearFixpoint.generateBands_values input.amplification 2 ticks
      ((Nat.zero_lt_succ 0).trans grows) (by decide) ⟨j, listLength ▸ hj⟩
    exact ⟨values.1, values.2.1⟩
  have present : band ∈ generated := (LinearFixpoint.firstEmptyBand_sound slacks generated valid eachValid found).1
  obtain ⟨j, hj, atIndex⟩ := List.mem_iff_getElem.mp present
  have bandValid := (LinearFixpoint.generateBands_values input.amplification 2 ticks
    ((Nat.zero_lt_succ 0).trans grows) (by decide) ⟨j, listLength ▸ hj⟩).1
  dsimp only
  rw [denominator]
  refine ⟨band, ?_, ?_, ?_, separates⟩
  · simpa only [ticksWidth, ticks] using found
  · rw [← atIndex]
    exact bandValid
  · simpa only [ticksWidth, Nat.cast_ofNat] using power

end TFNP.LinearSystem
