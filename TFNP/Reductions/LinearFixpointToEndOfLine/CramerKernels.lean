import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledSample
import TFNP.Reductions.LinearFixpointToEndOfLine.FlatDeterminant

/-!
# Executable Cramer recovery operations

Assemble an integer matrix with one replaced column, then apply the
determinant corrections to the sampled coordinates. The answer is
returned in the normal rational encoding used by fixed-point witnesses.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

def replaceColumn (input : MatrixTable Int × Nat × List Int) : MatrixTable Int :=
  input.1.zipWith (fun row entry =>
    row.zipIdx.map fun (value, j) => if j == input.2.1 then entry else value) input.2.2

theorem replaceColumn_entry (matrix : MatrixTable Int) (col : Nat) (rhs : List Int)
    (i j : Nat) (hi : i < matrix.length) (hr : i < rhs.length) (hj : j < matrix[i].length) :
    tableEntry (replaceColumn (matrix, col, rhs)) i j =
      if j = col then rhs[i] else matrix[i][j] := by
  have within : i < (replaceColumn (matrix, col, rhs)).length := by
    simp [replaceColumn, List.length_zipWith, hi, hr]
  unfold tableEntry
  rw [List.getElem?_eq_getElem within, Option.getD_some]
  have row : (replaceColumn (matrix, col, rhs))[i] =
      matrix[i].zipIdx.map (fun (a, k) => if k == col then rhs[i] else a) := by
    exact List.getElem_zipWith
  rw [row]
  have bound : j < (matrix[i].zipIdx.map (fun (a, k) => if k == col then rhs[i] else a)).length := by
    simpa only [List.length_map, List.length_zipIdx] using hj
  rw [List.getElem?_eq_getElem bound, Option.getD_some]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, beq_iff_eq]

theorem replaceColumn_matrix (matrix : MatrixTable Int) (rhs : List Int) (n : Nat) (col : Fin n)
    (height : n ≤ matrix.length) (width : ∀ row ∈ matrix, n ≤ row.length) (rhsLength : n ≤ rhs.length) :
    tableMatrix n (replaceColumn (matrix, col.val, rhs)) =
      (tableMatrix n matrix).updateCol col (fun i => rhs[i.val]'(i.isLt.trans_le rhsLength)) := by
  ext i j
  have hi := i.isLt.trans_le height
  have hj := j.isLt.trans_le (width matrix[i.val] (List.getElem_mem hi))
  change tableEntry (replaceColumn (matrix, col.val, rhs)) i.val j.val = _
  rw [replaceColumn_entry _ _ _ _ _ hi (i.isLt.trans_le rhsLength) hj, Matrix.updateCol_apply]
  by_cases same : j = col
  · subst j
    simp
  · have notValue : j.val ≠ col.val := fun h => same (Fin.ext h)
    simp only [ite_eq_right same, ite_eq_right notValue, tableMatrix, Matrix.of_apply, tableEntry,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]

/-- Construct the normalized rational represented by an integer quotient. -/
def quotientRational (numerator denominator : Int) : Rational :=
  let positive := denominator.natAbs
  let signed := if denominator < 0 then -numerator else numerator
  Rational.normalize ⟨signed, positive⟩

@[simp] theorem quotientRational_correct (a b : Int) :
    (quotientRational a b).toRat = Rat.divInt a b := by
  unfold quotientRational
  rw [Rational.normalize_toRat]
  simp only [Rational.toRat, Rat.mkRat_eq_divInt]
  split
  · rename_i neg
    rw [Int.ofNat_natAbs_of_nonpos neg.le, Rat.neg_divInt_neg]
  · rename_i nonneg
    rw [Int.natAbs_of_nonneg (not_lt.mp nonneg)]

def applyCorrections (input : ScaledSample × Int × List (Nat × Int)) : List Rational :=
  let (sample, determinant, corrections) := input
  let den := Int.ofNat sample.denominator
  let revisedDen := den * determinant
  sample.numerators.zipIdx.map fun (value, j) =>
    match corrections.find? (fun entry => entry.1 == j) with
    | none => quotientRational value den
    | some (_, correction) => quotientRational (value * determinant + correction) revisedDen

theorem applyCorrections_length (sample : ScaledSample) (determinant : Int) (corrections : List (Nat × Int)) :
    (applyCorrections (sample, determinant, corrections)).length = sample.numerators.length := by
  simp only [applyCorrections, List.length_map, List.length_zipIdx]

theorem applyCorrections_value (sample : ScaledSample) (determinant : Int) (corrections : List (Nat × Int))
    (j : Fin sample.numerators.length) :
    let result := applyCorrections (sample, determinant, corrections)
    (result[j.val]'((applyCorrections_length sample determinant corrections).symm ▸ j.isLt)).toRat =
      match corrections.find? (fun p => p.1 == j.val) with
      | none => Rat.divInt sample.numerators[j.val] sample.denominator
      | some (_, delta) => Rat.divInt (sample.numerators[j.val] * determinant + delta) (sample.denominator * determinant) := by
  simp only [applyCorrections, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split
  · exact quotientRational_correct ..
  · exact quotientRational_correct ..

theorem applyCorrections_at_basisPoint {m n r : Nat}
    (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int) (sample : ScaledSample)
    (width : sample.numerators.length = n) (positive : 0 < sample.denominator)
    (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n)
    (nonzero : (A.submatrix rows cols).det ≠ 0) (corrections : List (Nat × Int))
    (lookup : ∀ j : Fin n, (corrections.find? (fun p => p.1 == j.val)) =
      if pivot : ∃ k, cols k = j then
        let k := Classical.choose pivot
        let residual (i : Fin r) := rhs (rows i) * Int.ofNat sample.denominator -
          ∑ t, A (rows i) t * sample.numerators[t.val]'(width.symm ▸ t.isLt)
        some (j.val, ((A.submatrix rows cols).updateCol k residual).det)
      else none)
    (j : Fin n) :
    let result := applyCorrections (sample, (A.submatrix rows cols).det, corrections)
    let sampled (k : Fin n) := Rat.divInt (sample.numerators[k.val]'(width.symm ▸ k.isLt)) sample.denominator
    (result[j.val]'(by
      change j.val < (applyCorrections (sample, (A.submatrix rows cols).det, corrections)).length
      rw [applyCorrections_length, width]
      exact j.isLt)).toRat = basisPoint A rhs sampled rows cols j := by
  classical
  let sampled (k : Fin n) := Rat.divInt (sample.numerators[k.val]'(width.symm ▸ k.isLt)) sample.denominator
  let den : Int := sample.denominator
  let nums (k : Fin n) := sample.numerators[k.val]'(width.symm ▸ k.isLt)
  let residual (i : Fin r) := rhs (rows i) * den - ∑ t, A (rows i) t * nums t
  let B := A.submatrix rows cols
  have d : den ≠ 0 := by
    change (sample.denominator : Int) ≠ 0
    exact_mod_cast positive.ne'
  have scaled (i : Fin r) : (rhs (rows i) : Rat) - rowValue (A (rows i)) sampled =
      Rat.divInt (residual i) den := residual_eq_divInt (A (rows i)) (rhs (rows i)) nums den d
  let j' : Fin sample.numerators.length := ⟨j.val, width.symm ▸ j.isLt⟩
  have value := applyCorrections_value sample B.det corrections j'
  dsimp only at value ⊢
  rw [value]
  change (match corrections.find? (fun p => p.1 == j.val) with
      | none => _
      | some (_, delta) => Rat.divInt (nums j * B.det + delta) (den * B.det)) = _
  rw [lookup j]
  by_cases atPivot : ∃ k, cols k = j
  · let k := Classical.choose atPivot
    have selected : cols k = j := Classical.choose_spec atPivot
    simp only [dite_eq_left atPivot]
    have pointAt := basisPoint_at_pivot A rhs sampled rows cols k
    rw [selected, show (fun i => (rhs (rows i) : Rat) - rowValue (A (rows i)) sampled) =
      (fun i => Rat.divInt (residual i) den) from funext scaled] at pointAt
    rw [pointAt]
    exact (sample_add_correction_eq_divInt B residual (nums j) den d nonzero k).symm
  · simp only [dite_eq_right atPivot]
    exact (basisPoint_off_pivot A rhs sampled rows cols j atPivot).symm

ptime_compile replaceColumn
ptime_compile applyCorrections

end TFNP.LinearSystem
