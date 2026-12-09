import TFNP.Reductions.LinearFixpointToEndOfLine.SolveIntegerRegion

/-!
# Correctness of the computed integer basis correction

The pivot fold and Cramer driver compute the basis point used by the
stability argument. Their actual modulus can follow the residual sizes,
independently of the coefficient bound used to choose the mesh.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators
open RationalCircuit
open LinearFixpoint (SlackBand generateBands firstEmptyBand)

private theorem mem_of_index {α : Type} {xs : List α} {i : Nat} {x : α}
    (atIndex : xs[i]? = some x) : x ∈ xs := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [← same]
  exact List.getElem_mem inside

private theorem tableWidth (matrix : MatrixTable Int) (extra : List Int) (i j : Nat) :
    (tableEntry matrix i j).natAbs ≤ 2^(determinantCoefficientWidth matrix extra) := by
  unfold tableEntry
  cases rowEq : matrix[i]? with
  | none => simp
  | some row =>
    change (row[j]?.getD 0).natAbs ≤ _
    cases valueEq : row[j]? with
    | none => simp
    | some value =>
      exact (matrixEntry_width matrix extra row value (mem_of_index rowEq) (mem_of_index valueEq)).le

private theorem extraWidth (matrix : MatrixTable Int) (extra : List Int) (i : Nat) :
    (extra[i]?.getD 0).natAbs ≤ 2^(determinantCoefficientWidth matrix extra) := by
  cases valueEq : extra[i]? with
  | none => simp
  | some value =>
    exact (extraEntry_width matrix extra value (mem_of_index valueEq)).le

def IntegerRecoveryInput.recovered (input : IntegerRecoveryInput) (j : Fin input.sample.length) : Rat :=
  ((solveIntegerRegion input)[j.val]'((solveIntegerRegion_width input).symm ▸ j.isLt)).toRat

private theorem residual_getD (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (i : Fin input.rows.length) :
    let sample := scaleSample input.sample
    let nums (j : Fin input.sample.length) :=
      sample.numerators[j.val]'((scaleSample_length input.sample).symm ▸ j.isLt)
    (scaledResiduals (sample,input.rows))[i.val]?.getD 0 =
      input.rhs i * Int.ofNat sample.denominator - ∑ j, input.matrix i j * nums j := by
  let sample := scaleSample input.sample
  let nums (j : Fin input.sample.length) := sample.numerators[j.val]'((scaleSample_length input.sample).symm ▸ j.isLt)
  let ds := scaledResiduals (sample,input.rows)
  have inside : i.val < ds.length := by simpa only [ds, scaledResiduals, List.length_map] using i.isLt
  have positive := scaleSample_den_pos input.sample sampleValid
  have nonzero : (sample.denominator : Int) ≠ 0 := by exact_mod_cast positive.ne'
  have pointEq : (fun j => Rat.divInt (nums j) sample.denominator) = input.point :=
    funext (scaleSample_correct input.sample sampleValid)
  have derived := residual_eq_divInt (input.matrix i) (input.rhs i) nums _ nonzero
  rw [pointEq] at derived
  change ds[i.val]?.getD 0 = _
  rw [List.getElem?_eq_getElem inside, Option.getD_some]
  have same := (integerRecovery_residual input sampleValid rectangular i).trans derived
  simp only [Rat.divInt_eq_div, Int.cast_natCast] at same
  have denNZ : (sample.denominator : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  exact_mod_cast (div_left_inj₀ denNZ).mp same

/-- When the band search succeeds, the assembly computes the exact basis point for rows selected by that band. -/
theorem solveIntegerRegion_basis (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (band : SlackBand) (bandValid : band.lower.valid = true)
    (found : firstEmptyBand
      (residualRationals ((scaleSample input.sample).denominator,
        scaledResiduals (scaleSample input.sample,input.rows)),
        generateBands (input.amplification,input.bandDenominator,input.rows.map fun _ => ())) = some band) :
    ∃ (r : Nat) (rows : Fin r ↪ Fin input.rows.length) (cols : Fin r ↪ Fin input.sample.length),
      (input.matrix.submatrix rows cols).det ≠ 0 ∧
      (∀ k, |(input.rhs (rows k) : Rat) - rowValue (input.matrix (rows k)) input.point| ≤ band.lower.toRat) ∧
      (∀ i, |(input.rhs i : Rat) - rowValue (input.matrix i) input.point| ≤ band.lower.toRat →
        ∃ α : Fin r → Rat, ∀ j, (input.matrix i j : Rat) = ∑ k, α k * (input.matrix (rows k) j : Rat)) ∧
      input.recovered = basisPoint input.matrix input.rhs input.point rows cols := by
  classical
  let sample := scaleSample input.sample
  let residuals := scaledResiduals (sample,input.rows)
  let active := tightRows (sample.denominator,residuals,band.lower)
  let columns := input.sample.map fun _ => ()
  let matrix := input.rows.map IntegerConstraint.coefficients
  let mod := determinantModulus (columns,matrix,residuals)
  let width := determinantCoefficientWidth matrix residuals
  let pivots := selectPivots mod matrix active columns
  let data := computeCramerData (mod,matrix,pivots,residuals)
  have samplePos := scaleSample_den_pos input.sample sampleValid
  have bandPos := ((Rational.valid_iff _).mp bandValid).1
  have within : ∀ i ∈ active, i < input.rows.length := by
    intro i present
    have h := ((tightRows_mem sample.denominator residuals band.lower samplePos bandPos i).mp present).choose
    simpa only [residuals, scaledResiduals, List.length_map] using h
  have wide : 2^((columns.length + 1 + width) * (columns.length + 1) + 2) ≤ mod+1 :=
    (determinantModulus_succ columns matrix residuals).ge
  obtain ⟨rows, colIndex, entries, near, nonsingular, spanning⟩ :=
    selectPivots_basis mod matrix input.rows.length active columns width within
      (fun i _ j _ => tableWidth matrix residuals i j) wide
  let r := pivots.length
  let axesEq : columns.length = input.sample.length := List.length_map _
  let cols : Fin r ↪ Fin input.sample.length := colIndex.trans (finCongr axesEq).toEmbedding
  let basis := tableMatrix r (pivotMatrix matrix pivots)
  have basisEq : basis = input.matrix.submatrix rows cols := by
    ext i j
    change tableMatrix r (pivotMatrix matrix pivots) i j = tableEntry matrix (rows i).val (cols j).val
    rw [pivotMatrix_entry, (entries i).1, show (cols j).val = pivots[j.val].2 from (entries j).2]
  have nonzero : (input.matrix.submatrix rows cols).det ≠ 0 := nonsingular
  have rank : r ≤ columns.length := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective colIndex colIndex.injective
  have residue (i : Fin r) :
      residuals[pivots[i.val].1]?.getD 0 =
        input.rhs (rows i) * Int.ofNat sample.denominator -
          ∑ j, input.matrix (rows i) j * sample.numerators[j.val]'((scaleSample_length input.sample).symm ▸ j.isLt) := by
    rw [← (entries i).1]
    exact residual_getD input sampleValid rectangular (rows i)
  have cramerWide : 2^((r+width)*r+2) ≤ mod+1 := by
    apply le_trans _ wide
    apply Nat.pow_le_pow_right (by decide)
    have larger := Nat.mul_le_mul (show r+width ≤ columns.length+1+width by omega)
      (show r ≤ columns.length+1 by omega)
    omega
  have matrixFits p (_ : p ∈ pivots) q (_ : q ∈ pivots) := tableWidth matrix residuals p.1 q.2
  have residualFits p (_ : p ∈ pivots) := extraWidth matrix residuals p.1
  have unique : Function.Injective (fun i : Fin r => pivots[i.val].2) := by
    intro i j eq
    apply cols.injective
    exact Fin.ext ((entries i).2.trans (eq.trans (entries j).2.symm))
  have detEq : data.1 = (input.matrix.submatrix rows cols).det :=
    ((computeCramerData_value mod matrix pivots residuals width matrixFits residualFits cramerWide).1).trans
      (congrArg Matrix.det basisEq)
  let numerators (j : Fin input.sample.length) :=
    sample.numerators[j.val]'((scaleSample_length input.sample).symm ▸ j.isLt)
  let rhsVector (i : Fin r) :=
    input.rhs (rows i) * Int.ofNat sample.denominator -
      ∑ j, input.matrix (rows i) j * numerators j
  have lookup (j : Fin input.sample.length) :
      (data.2.find? (fun p => p.1 == j.val)) =
        if pivot : ∃ k, cols k = j then
          some (j.val, ((input.matrix.submatrix rows cols).updateCol (Classical.choose pivot) rhsVector).det)
        else none := by
    have checked := computeCramerData_find mod matrix pivots residuals width matrixFits residualFits cramerWide unique j.val
    change (data.2.find? (fun p => p.1 == j.val)) =
      (if pivot : ∃ k : Fin r, pivots[k.val].2 = j.val then
        some (j.val, (basis.updateCol (Classical.choose pivot) (fun k => residuals[pivots[k.val].1]?.getD 0)).det)
      else none) at checked
    have existsIff : (∃ k : Fin r, pivots[k.val].2 = j.val) ↔ ∃ k, cols k = j := by
      constructor
      · rintro ⟨k,h⟩
        exact ⟨k,Fin.ext ((entries k).2.trans h)⟩
      · rintro ⟨k,h⟩
        exact ⟨k,(entries k).2.symm.trans (congrArg Fin.val h)⟩
    by_cases pivot : ∃ k, cols k = j
    · rw [dite_eq_left pivot, checked, dite_eq_left (existsIff.mpr pivot), basisEq,
        show (fun k : Fin r => residuals[pivots[k.val].1]?.getD 0) = rhsVector from funext residue]
      have indexed := Classical.choose_spec (existsIff.mpr pivot)
      have colEq : cols (Classical.choose (existsIff.mpr pivot)) = j :=
        Fin.ext ((entries _).2.trans indexed)
      have same : Classical.choose (existsIff.mpr pivot) = Classical.choose pivot :=
        cols.injective (colEq.trans (Classical.choose_spec pivot).symm)
      rw [same]
    · rw [dite_eq_right pivot, checked, dite_eq_right (fun h => pivot (existsIff.mp h))]
  have activeIff (i : Fin input.rows.length) : i.val ∈ active ↔
      |(input.rhs i : Rat) - rowValue (input.matrix i) input.point| ≤ band.lower.toRat :=
    integerRecovery_active input sampleValid rectangular band.lower bandPos i
  refine ⟨r,rows,cols,nonzero, fun k => (activeIff (rows k)).mp (near k), ?_, ?_⟩
  · intro i tight
    obtain ⟨α, h⟩ := spanning i ((activeIff i).mpr tight)
    exact ⟨α, fun j => h (j.cast axesEq.symm)⟩
  · have assembled : solveIntegerRegion input = applyCorrections (sample,data.1,data.2) := by
      unfold solveIntegerRegion
      dsimp only
      rw [found]
      let folded := computeCramerData (mod,matrix,selectPivotsFold (mod,matrix,active,columns),residuals)
      change applyCorrections (sample,folded.1,folded.2) = _
      rw [show folded = data by simp only [folded, data, selectPivotsFold_eq, pivots]]
    rw [detEq] at assembled
    have pointEq : (fun j => Rat.divInt (numerators j) sample.denominator) = input.point :=
      funext (scaleSample_correct input.sample sampleValid)
    funext j
    have answer := applyCorrections_at_basisPoint input.matrix input.rhs sample
      (scaleSample_length input.sample) samplePos rows cols nonzero data.2 lookup j
    change ((solveIntegerRegion input)[j.val]'((solveIntegerRegion_width input).symm ▸ j.isLt)).toRat = _
    rw [List.getElem_of_eq assembled]
    exact answer.trans (congrArg (fun p => basisPoint input.matrix input.rhs p rows cols j) pointEq)

/-- The executable integer recovery satisfies every inequality and makes the
designated approximately satisfied equalities exact. -/
theorem solveIntegerRegion_feasible (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true)
    (rectangular : ∀ row ∈ input.rows, row.coefficients.length = input.sample.length)
    (equations : Fin input.rows.length → Prop) (width : Nat)
    (bounded : ∀ i j, (input.matrix i j).natAbs ≤ 2^width)
    (amplification : input.amplification = 2^amplificationExponent input.sample.length width)
    (denominator : input.bandDenominator = 2 * input.amplification^(input.rows.length+1))
    (approximate : ∀ i, equations i →
      |(input.rhs i : Rat) - rowValue (input.matrix i) input.point| ≤
        sampleTolerance input.rows.length input.sample.length width)
    (feasible : ∀ i, ¬ equations i → rowValue (input.matrix i) input.point ≤ input.rhs i) :
    (∀ i, rowValue (input.matrix i) input.recovered ≤ input.rhs i) ∧
      ∀ i, equations i → rowValue (input.matrix i) input.recovered = input.rhs i := by
  let m := input.rows.length
  let n := input.sample.length
  let factor : Rat := (2 : Rat)^amplificationExponent n width
  let tol := sampleTolerance m n width
  obtain ⟨grows, large, small, denEq⟩ := sampleBandParameters m n width
  have factorEq : (input.amplification : Rat) = factor := by
    unfold factor
    exact_mod_cast amplification
  have rises : 1 < input.amplification := by
    have positive : (1 : Rat) < input.amplification := factorEq ▸ grows
    exact_mod_cast positive
  have tolEq : (1 : Rat) / (2 * (input.amplification : Rat)^(m+1)) = tol := by
    rw [factorEq]
    exact denEq.symm
  obtain ⟨band, found, valid, ⟨k, kr, lower, upper⟩, separates⟩ :=
    integerRecovery_band input rises denominator
  change band.lower.toRat = (1 : Rat) / (2 * (input.amplification : Rat)^(m+1)) *
    (input.amplification : Rat)^k at lower
  change band.upper.toRat = (1 : Rat) / (2 * (input.amplification : Rat)^(m+1)) *
    (input.amplification : Rat)^(k+1) at upper
  rw [tolEq, factorEq] at lower upper
  have tolPos : 0 < tol := sampleTolerance_pos m n width
  have thresholdLower : tol ≤ band.lower.toRat := by
    rw [lower]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) grows.le) tolPos.le
  have thresholdUpper : band.lower.toRat ≤ tol * factor^m := by
    rw [lower]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ grows.le kr) tolPos.le
  have nextThreshold : band.upper.toRat = factor * band.lower.toRat := by
    rw [upper, lower, pow_succ]
    ring
  have gap (i : Fin m) :
      let residual := (input.rhs i : Rat) - rowValue (input.matrix i) input.point
      residual ≤ band.lower.toRat ∨ factor * band.lower.toRat < residual := by
    let sample := scaleSample input.sample
    let ds := scaledResiduals (sample,input.rows)
    have inside : i.val < ds.length := by simpa only [ds, scaledResiduals, List.length_map] using i.isLt
    let q : Rational := (⟨ds[i.val],sample.denominator⟩ : Rational).normalize
    have present : q ∈ residualRationals (sample.denominator,ds) :=
      List.mem_map.mpr ⟨ds[i.val], List.getElem_mem inside, rfl⟩
    have value : q.toRat = (input.rhs i : Rat) - rowValue (input.matrix i) input.point := by
      rw [show q.toRat = Rat.divInt ds[i.val] sample.denominator from Rational.normalize_toRat _]
      exact integerRecovery_residual input sampleValid rectangular i
    have separated := separates q present
    rwa [value, nextThreshold] at separated
  obtain ⟨r, rows, cols, nonzero, near, span, recovered⟩ :=
    solveIntegerRegion_basis input sampleValid rectangular band valid found
  have rank : r ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective cols cols.injective
  rw [recovered]
  exact basisPoint_of_separated_sample input.matrix input.rhs input.point equations width bounded tol
    factor band.lower.toRat tolPos thresholdLower thresholdUpper large small approximate feasible gap
    rank rows cols nonzero near span

private theorem applyCorrections_valid (input : ScaledSample × Int × List (Nat × Int)) :
    ∀ q ∈ applyCorrections input, q.valid = true := by
  rcases input with ⟨sample,determinant,corrections⟩
  intro q present
  unfold applyCorrections at present
  dsimp only at present
  obtain ⟨⟨value,index⟩, _, rfl⟩ := List.mem_map.mp present
  cases entry : corrections.find? (fun entry => entry.1 == index) with
  | none => simp only [quotientRational, Rational.normalize_valid]
  | some entryValue =>
    rcases entryValue with ⟨_,delta⟩
    simp only [quotientRational, Rational.normalize_valid]

theorem solveIntegerRegion_valid (input : IntegerRecoveryInput)
    (sampleValid : ∀ q ∈ input.sample, q.valid = true) :
    ∀ q ∈ solveIntegerRegion input, q.valid = true := by
  intro q present
  unfold solveIntegerRegion at present
  dsimp only at present
  split at present
  · exact sampleValid q present
  · exact applyCorrections_valid _ q present

end TFNP.LinearSystem
