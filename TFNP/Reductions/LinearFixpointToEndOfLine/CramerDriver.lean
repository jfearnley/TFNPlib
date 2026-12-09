import TFNP.Reductions.LinearFixpointToEndOfLine.CramerKernels
import TFNP.Reductions.LinearFixpointToEndOfLine.PivotSearch

/-!
# Computing the Cramer determinants

Assemble the selected basis once. Keep its determinant and compute one
replaced-column determinant for each pivot.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

abbrev CramerData := Int × List (Nat × Int)

def computeCramerData (input : Nat × MatrixTable Int × List Pivot × List Int) : CramerData :=
  let (modulus, source, pivots, residuals) := input
  let axes := pivots.map fun _ => ()
  let basis := pivotMatrix source pivots
  let rhs := pivots.map fun p => residuals[p.1]?.getD 0
  let det := flatDeterminant (modulus, (axes, basis))
  let replaced := pivots.zipIdx.map fun (p, j) =>
    (p.2, flatDeterminant (modulus, (axes, replaceColumn (basis, j, rhs))))
  (det, replaced)

@[simp] theorem pivotMatrix_length (source : MatrixTable Int) (pivots : List Pivot) :
    (pivotMatrix source pivots).length = pivots.length := List.length_map _

private theorem pivotMatrix_row_length (source : MatrixTable Int) (pivots : List Pivot)
    (row : List Int) (present : row ∈ pivotMatrix source pivots) : row.length = pivots.length := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp present
  exact List.length_map _

theorem computeCramerData_length (modulus : Nat) (source : MatrixTable Int) (pivots : List Pivot)
    (residuals : List Int) : (computeCramerData (modulus, source, pivots, residuals)).2.length = pivots.length := by
  simp only [computeCramerData, List.length_map, List.length_zipIdx]

private theorem matrix_of_pivot_residuals (pivots : List Pivot) (residuals : List Int)
    (i : Fin pivots.length) :
    (pivots.map (fun p => residuals[p.1]?.getD 0))[i.val]'(by simpa only [List.length_map] using i.isLt) =
      residuals[pivots[i.val].1]?.getD 0 := List.getElem_map ..

theorem computeCramerData_value (modulus : Nat) (source : MatrixTable Int) (pivots : List Pivot)
    (residuals : List Int) (width : Nat)
    (matrixFits : ∀ p ∈ pivots, ∀ q ∈ pivots, (tableEntry source p.1 q.2).natAbs ≤ 2^width)
    (residualFits : ∀ p ∈ pivots, (residuals[p.1]?.getD 0).natAbs ≤ 2^width)
    (large : 2^((pivots.length + width) * pivots.length + 2) ≤ modulus+1) :
    let data := computeCramerData (modulus, source, pivots, residuals)
    let basis := tableMatrix pivots.length (pivotMatrix source pivots)
    let rhs (i : Fin pivots.length) := residuals[pivots[i.val].1]?.getD 0
    data.1 = basis.det ∧
      ∀ j : Fin pivots.length,
        data.2[j.val]'((computeCramerData_length modulus source pivots residuals).symm ▸ j.isLt) =
          (pivots[j.val].2, (basis.updateCol j rhs).det) := by
  let axes := pivots.map fun _ => ()
  let table := pivotMatrix source pivots
  let basis := tableMatrix pivots.length table
  let rhs (i : Fin pivots.length) := residuals[pivots[i.val].1]?.getD 0
  let rhsList := pivots.map fun p => residuals[p.1]?.getD 0
  have base : (computeCramerData (modulus, source, pivots, residuals)).1 = basis.det :=
    pivotDeterminant_eq modulus source pivots width matrixFits large
  refine ⟨base, ?_⟩
  intro j
  have replace :
      tableMatrix pivots.length (replaceColumn (table, j.val, rhsList)) = basis.updateCol j rhs := by
    apply (replaceColumn_matrix table rhsList pivots.length j (by simp [table]) _ (by simp [rhsList])).trans
    · congr 1
      funext i
      exact matrix_of_pivot_residuals pivots residuals i
    · intro row present
      exact (pivotMatrix_row_length source pivots row present).ge
  have bound (i k : Fin pivots.length) : ((basis.updateCol j rhs) i k).natAbs ≤ 2^width := by
    rw [Matrix.updateCol_apply]
    split
    · exact residualFits _ (List.getElem_mem i.isLt)
    · change (tableMatrix pivots.length (pivotMatrix source pivots) i k).natAbs ≤ _
      rw [pivotMatrix_entry]
      exact matrixFits _ (List.getElem_mem i.isLt) _ (List.getElem_mem k.isLt)
  have size := (det_natAbs_le _ _ bound).trans (determinantBound_le_power pivots.length width)
  have twice : 2 * (basis.updateCol j rhs).det.natAbs < modulus+1 := by
    rw [Nat.pow_add] at large
    have h := Nat.two_pow_pos ((pivots.length + width) * pivots.length)
    omega
  have computed := flatDeterminant_eq_det modulus axes (replaceColumn (table, j.val, rhsList))
    (by rw [show axes.length = pivots.length from List.length_map _ , replace]; exact twice)
  rw [show axes.length = pivots.length from List.length_map _, replace] at computed
  simp only [computeCramerData, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  exact congrArg (fun value => (pivots[j.val].2, value)) computed

/-- A correction generated for one pivot column is recovered by searching
the indexed output, since nonsingularity makes the pivot columns distinct. -/
theorem computeCramerData_find (modulus : Nat) (source : MatrixTable Int) (pivots : List Pivot)
    (residuals : List Int) (width : Nat)
    (matrixFits : ∀ p ∈ pivots, ∀ q ∈ pivots, (tableEntry source p.1 q.2).natAbs ≤ 2^width)
    (residualFits : ∀ p ∈ pivots, (residuals[p.1]?.getD 0).natAbs ≤ 2^width)
    (large : 2^((pivots.length + width) * pivots.length + 2) ≤ modulus+1)
    (unique : Function.Injective (fun j : Fin pivots.length => pivots[j.val].2)) (col : Nat) :
    let data := computeCramerData (modulus, source, pivots, residuals)
    let basis := tableMatrix pivots.length (pivotMatrix source pivots)
    let rhs (i : Fin pivots.length) := residuals[pivots[i.val].1]?.getD 0
    (data.2.find? (fun p => p.1 == col)) =
      if selected : ∃ j : Fin pivots.length, pivots[j.val].2 = col then
        some (col, (basis.updateCol (Classical.choose selected) rhs).det)
      else none := by
  classical
  let data := computeCramerData (modulus, source, pivots, residuals)
  let basis := tableMatrix pivots.length (pivotMatrix source pivots)
  let rhs (i : Fin pivots.length) := residuals[pivots[i.val].1]?.getD 0
  have length : data.2.length = pivots.length := computeCramerData_length modulus source pivots residuals
  have values := (computeCramerData_value modulus source pivots residuals width matrixFits residualFits large).2
  change data.2.find? (fun p => p.1 == col) = _
  by_cases selected : ∃ j : Fin pivots.length, pivots[j.val].2 = col
  · let j := Classical.choose selected
    have hj : pivots[j.val].2 = col := Classical.choose_spec selected
    have validIndex : j.val < data.2.length := length.symm ▸ j.isLt
    simp only [dite_eq_left selected]
    cases found : data.2.find? (fun p => p.1 == col) with
    | none =>
      have rejects := List.find?_eq_none.mp found data.2[j.val] (List.getElem_mem validIndex)
      have eq : data.2[j.val] = (pivots[j.val].2, (basis.updateCol j rhs).det) := values j
      rw [eq, hj] at rejects
      simp at rejects
    | some pair =>
      obtain ⟨k, hk, same⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some found)
      let i : Fin pivots.length := ⟨k, length ▸ hk⟩
      have eq : data.2[k] = (pivots[i.val].2, (basis.updateCol i rhs).det) := values i
      have first := (List.find?_eq_some_iff_append.mp found).1
      rw [← same, eq, beq_iff_eq] at first
      have iEq : i = j := unique (first.trans hj.symm)
      rw [← same, eq]
      change some (pivots[i.val].2, (basis.updateCol i rhs).det) = some (col, (basis.updateCol j rhs).det)
      apply congrArg some
      calc
        _ = (pivots[j.val].2, (basis.updateCol j rhs).det) :=
          congrArg (fun z : Fin pivots.length => (pivots[z.val].2, (basis.updateCol z rhs).det)) iEq
        _ = (col, (basis.updateCol j rhs).det) :=
          congrArg (fun colIndex => (colIndex, (basis.updateCol j rhs).det)) hj
  · rw [dite_eq_right selected]
    apply List.find?_eq_none.mpr
    intro pair present h
    obtain ⟨k, hk, same⟩ := List.mem_iff_getElem.mp present
    let i : Fin pivots.length := ⟨k, length ▸ hk⟩
    have eq : data.2[k] = (pivots[i.val].2, (basis.updateCol i rhs).det) := values i
    rw [← same, eq, beq_iff_eq] at h
    exact selected ⟨i, h⟩

end TFNP.LinearSystem
