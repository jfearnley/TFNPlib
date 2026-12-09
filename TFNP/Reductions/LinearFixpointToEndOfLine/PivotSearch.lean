module

public import TFNP.Reductions.LinearFixpointToEndOfLine.FlatDeterminant
public import TFNP.Reductions.LinearFixpointToEndOfLine.MaximalMinor
public import TFNP.Reductions.LinearFixpointToEndOfLine.LinearSystem

/-!
# Search for a maximal nonsingular minor

At every round, test all candidate row and column pairs and append the
first pair whose enlarged minor is nonsingular. Each successful round
increases the dimension. The maximal-minor theorem then gives the row
span required by the rounding procedure.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

@[expose] public section

abbrev Pivot := Nat × Nat

def pivotMatrix (source : MatrixTable Int) (pivots : List Pivot) : MatrixTable Int :=
  pivots.map fun row => pivots.map fun col => tableEntry source row.1 col.2

def pivotDeterminant (modulus : Nat) (source : MatrixTable Int) (pivots : List Pivot) : Int :=
  flatDeterminant (modulus, (pivots.map fun _ => (), pivotMatrix source pivots))

def extendPivots (accept : List Pivot → Bool) (candidates : List Pivot) :
    List Unit → List Pivot → List Pivot
  | [], pivots => pivots
  | _ :: fuel, pivots =>
    match candidates.find? (fun p => accept (pivots ++ [p])) with
    | none => pivots
    | some p => extendPivots accept candidates fuel (pivots ++ [p])

/-- The columns are counted by a unary axis list, allowing one more trial
than the number of columns. -/
def selectPivots (modulus : Nat) (source : MatrixTable Int) (active : List Nat)
    (columns : List Unit) : List Pivot :=
  let limit := columns.length + 1
  let indices := columns.zipIdx.map Prod.snd
  let candidates := active.flatMap fun row => indices.map fun col => (row, col)
  extendPivots (fun pivots => pivots.length ≤ limit && pivotDeterminant modulus source pivots != 0)
    candidates (() :: columns) []

theorem extendPivots_spec (accept : List Pivot → Bool) (candidates : List Pivot) (limit : Nat)
    (dimension : ∀ pivots, (∀ p ∈ pivots, p ∈ candidates) → accept pivots → pivots.length ≤ limit)
    (fuel : List Unit) (pivots : List Pivot) (long : limit < pivots.length + fuel.length)
    (chosen : ∀ p ∈ pivots, p ∈ candidates) (accepted : accept pivots) :
    let found := extendPivots accept candidates fuel pivots
    (∀ p ∈ found, p ∈ candidates) ∧ accept found ∧
      (∀ p ∈ candidates, ¬accept (found ++ [p])) := by
  induction fuel generalizing pivots with
  | nil =>
    have small := dimension pivots chosen accepted
    simp only [List.length_nil, Nat.add_zero] at long
    omega
  | cons tick fuel ih =>
    rw [extendPivots]
    split
    · rename_i none
      exact ⟨chosen, accepted, List.find?_eq_none.mp none⟩
    · rename_i p found
      obtain ⟨accepts, before, after, shape, _⟩ := List.find?_eq_some_iff_append.mp found
      have candidate : p ∈ candidates := by simp [shape]
      apply ih (pivots ++ [p]) _ _ accepts
      · simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at long
        omega
      · simp only [List.mem_append, List.mem_singleton]
        exact fun q h => h.elim (chosen q) (fun eq => eq ▸ candidate)

theorem pivotMatrix_entry (source : MatrixTable Int) (pivots : List Pivot)
    (i j : Fin pivots.length) :
    tableMatrix pivots.length (pivotMatrix source pivots) i j =
      tableEntry source pivots[i.val].1 pivots[j.val].2 := by
  simp only [tableMatrix, Matrix.of_apply, pivotMatrix, tableEntry, List.getElem?_map,
    List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
    Option.map_some, Option.getD_some]

theorem pivotDeterminant_eq (modulus : Nat) (source : MatrixTable Int) (pivots : List Pivot)
    (width : Nat) (bounded : ∀ p ∈ pivots, ∀ q ∈ pivots, (tableEntry source p.1 q.2).natAbs ≤ 2^width)
    (large : 2^((pivots.length + width) * pivots.length + 2) ≤ modulus + 1) :
    pivotDeterminant modulus source pivots = (tableMatrix pivots.length (pivotMatrix source pivots)).det := by
  let M := tableMatrix pivots.length (pivotMatrix source pivots)
  have boundM (i j : Fin pivots.length) : (M i j).natAbs ≤ 2^width := by
    rw [show M i j = tableEntry source _ _ from pivotMatrix_entry source pivots i j]
    exact bounded _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
  have small := (det_natAbs_le M (2^width) boundM).trans (determinantBound_le_power pivots.length width)
  have positive : 0 < 2^((pivots.length + width) * pivots.length) := Nat.two_pow_pos _
  have capacity : 2 * M.det.natAbs < modulus + 1 := by
    rw [Nat.pow_add] at large
    omega
  have expanded : 2 * (tableMatrix (pivots.map fun _ => ()).length (pivotMatrix source pivots)).det.natAbs <
      modulus + 1 := by
    rw [List.length_map]
    exact capacity
  unfold pivotDeterminant
  have recovered := flatDeterminant_eq_det modulus (pivots.map fun _ => ()) (pivotMatrix source pivots) expanded
  rw [List.length_map] at recovered
  exact recovered

theorem pivots_col_injective (source : MatrixTable Int) (pivots : List Pivot)
    (accepted : (tableMatrix pivots.length (pivotMatrix source pivots)).det ≠ 0) :
    Function.Injective (fun j : Fin pivots.length => pivots[j.val].2) := by
  intro i j eq
  by_contra different
  apply accepted
  apply Matrix.det_zero_of_column_eq different
  intro k
  change pivots[i.val].2 = pivots[j.val].2 at eq
  rw [pivotMatrix_entry, pivotMatrix_entry, eq]

theorem pivots_row_injective (source : MatrixTable Int) (pivots : List Pivot)
    (accepted : (tableMatrix pivots.length (pivotMatrix source pivots)).det ≠ 0) :
    Function.Injective (fun i : Fin pivots.length => pivots[i.val].1) := by
  intro i j eq
  by_contra different
  apply accepted
  apply Matrix.det_zero_of_row_eq different
  funext k
  change pivots[i.val].1 = pivots[j.val].1 at eq
  rw [pivotMatrix_entry, pivotMatrix_entry, eq]

/-- Select a nonsingular minor containing only active rows. Every
enlargement by another active row and an arbitrary column is singular. -/
theorem selectPivots_spec (modulus : Nat) (source : MatrixTable Int) (active : List Nat)
    (columns : List Unit) (width : Nat)
    (bounded : ∀ i ∈ active, ∀ j < columns.length, (tableEntry source i j).natAbs ≤ 2^width)
    (large : 2^((columns.length + 1 + width) * (columns.length + 1) + 2) ≤ modulus + 1) :
    let pivots := selectPivots modulus source active columns
    (∀ p ∈ pivots, p.1 ∈ active ∧ p.2 < columns.length) ∧
      pivots.length ≤ columns.length ∧
      (tableMatrix pivots.length (pivotMatrix source pivots)).det ≠ 0 ∧
      ∀ i ∈ active, ∀ j < columns.length,
        let extended := pivots ++ [(i, j)]
        (tableMatrix extended.length (pivotMatrix source extended)).det = 0 := by
  let limit := columns.length + 1
  let indices := columns.zipIdx.map Prod.snd
  let candidates := active.flatMap fun row => indices.map fun col => (row, col)
  let accept := fun pivots : List Pivot => pivots.length ≤ limit && pivotDeterminant modulus source pivots != 0
  have member (p : Pivot) : p ∈ candidates ↔ p.1 ∈ active ∧ p.2 < columns.length := by
    rcases p with ⟨i, j⟩
    change (i, j) ∈ active.flatMap (fun row => indices.map fun col => (row, col)) ↔ _
    have indices_eq : indices = List.range columns.length := by
      simp only [indices, List.zipIdx_map_snd, List.range_eq_range']
    simp only [indices_eq, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_range]
    constructor
    · rintro ⟨row, hr, col, hc, rfl, rfl⟩
      exact ⟨hr, hc⟩
    · rintro ⟨hr, hc⟩
      exact ⟨i, hr, j, hc, rfl, rfl⟩
  have eqDet (pivots : List Pivot) (members : ∀ p ∈ pivots, p ∈ candidates)
      (length : pivots.length ≤ limit) :
      pivotDeterminant modulus source pivots =
        (tableMatrix pivots.length (pivotMatrix source pivots)).det := by
    apply pivotDeterminant_eq modulus source pivots width
    · intro p hp q hq
      exact bounded p.1 ((member p).mp (members p hp)).1 q.2 ((member q).mp (members q hq)).2
    · apply Nat.le_trans _ large
      refine Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ?_ 2)
      exact Nat.mul_le_mul (Nat.add_le_add_right length width) length
  have accepted_iff (pivots : List Pivot) (members : ∀ p ∈ pivots, p ∈ candidates)
      (length : pivots.length ≤ limit) :
      accept pivots ↔ (tableMatrix pivots.length (pivotMatrix source pivots)).det ≠ 0 := by
    simp [accept, length, eqDet pivots members length]
  have dimension (pivots : List Pivot) (members : ∀ p ∈ pivots, p ∈ candidates)
      (accepted : accept pivots) : pivots.length ≤ columns.length := by
    have length : pivots.length ≤ limit := by
      change (decide (pivots.length ≤ limit) && (pivotDeterminant modulus source pivots != 0)) = true at accepted
      rw [Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact accepted.1
    have injective := pivots_col_injective source pivots ((accepted_iff pivots members length).mp accepted)
    let map : Fin pivots.length → Fin columns.length := fun j =>
      ⟨pivots[j.val].2, ((member _).mp (members _ (List.getElem_mem j.isLt))).2⟩
    have map_injective : Function.Injective map := fun _ _ h => injective (congrArg Fin.val h)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective map map_injective
  have emptyOK : accept [] := by
    apply (accepted_iff [] (by simp) (Nat.zero_le limit)).mpr
    simp
  obtain ⟨chosen, accepted, maximal⟩ :=
    extendPivots_spec accept candidates columns.length dimension (() :: columns) []
      (by simp) (by simp) emptyOK
  let pivots := selectPivots modulus source active columns
  change (∀ p ∈ pivots, p ∈ candidates) at chosen
  change accept pivots at accepted
  change ∀ p ∈ candidates, ¬accept (pivots ++ [p]) at maximal
  have size := dimension pivots chosen accepted
  refine ⟨fun p hp => (member p).mp (chosen p hp), size,
    (accepted_iff pivots chosen (Nat.le_succ_of_le size)).mp accepted, ?_⟩
  intro i hi j hj
  have candidate : (i, j) ∈ candidates := (member _).mpr ⟨hi, hj⟩
  have extended (p : Pivot) (h : p ∈ pivots ++ [(i, j)]) : p ∈ candidates := by
    rw [List.mem_append, List.mem_singleton] at h
    exact h.elim (chosen p) (fun eq => eq ▸ candidate)
  have boundedExtension : (pivots ++ [(i, j)]).length ≤ limit := by
    simpa only [List.length_append, List.length_singleton] using Nat.add_le_add_right size 1
  by_contra nonzero
  exact maximal _ candidate ((accepted_iff _ extended boundedExtension).mpr nonzero)

private theorem get_pivot_append (pivots : List Pivot) (p : Pivot) (i : Fin (pivots.length + 1)) :
    (pivots ++ [p])[i.val]'(by simpa only [List.length_append, List.length_singleton] using i.isLt) =
      Fin.snoc (α := fun _ => Pivot) (fun k => pivots[k.val]) p i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [Fin.snoc_last]
    calc
      _ = [p][0] := by
        simpa only [Fin.val_last, Nat.zero_add] using
          (List.getElem_append_right' (l₁ := pivots) (l₂ := [p]) (i := 0) (by simp)).symm
      _ = p := rfl
  · rw [Fin.snoc_castSucc]
    exact List.getElem_append_left k.isLt

/-- The selected rows span all active rows when viewed as a rational
matrix. Their natural row and column indices are exactly the returned
pivot pairs in order. -/
theorem selectPivots_basis (modulus : Nat) (source : MatrixTable Int) (m : Nat)
    (active : List Nat) (columns : List Unit) (width : Nat)
    (active_valid : ∀ i ∈ active, i < m)
    (bounded : ∀ i ∈ active, ∀ j < columns.length, (tableEntry source i j).natAbs ≤ 2^width)
    (large : 2^((columns.length + 1 + width) * (columns.length + 1) + 2) ≤ modulus + 1) :
    let pivots := selectPivots modulus source active columns
    let A : Matrix (Fin m) (Fin columns.length) Int := Matrix.of fun i j => tableEntry source i.val j.val
    ∃ (rows : Fin pivots.length ↪ Fin m) (cols : Fin pivots.length ↪ Fin columns.length),
      (∀ i, (rows i).val = pivots[i.val].1 ∧ (cols i).val = pivots[i.val].2) ∧
      (∀ i, (rows i).val ∈ active) ∧ (A.submatrix rows cols).det ≠ 0 ∧
      ∀ i : Fin m, i.val ∈ active →
        ∃ α : Fin pivots.length → Rat, ∀ j, (A i j : Rat) = ∑ k, α k * (A (rows k) j : Rat) := by
  let pivots := selectPivots modulus source active columns
  let A : Matrix (Fin m) (Fin columns.length) Int := Matrix.of fun i j => tableEntry source i.val j.val
  obtain ⟨valid, _, nonzero, maximal⟩ := selectPivots_spec modulus source active columns width bounded large
  change (∀ p ∈ pivots, p.1 ∈ active ∧ p.2 < columns.length) at valid
  let rows : Fin pivots.length ↪ Fin m :=
    ⟨fun i => ⟨pivots[i.val].1, active_valid _ (valid _ (List.getElem_mem i.isLt)).1⟩,
      fun _ _ h => pivots_row_injective source pivots nonzero (congrArg Fin.val h)⟩
  let cols : Fin pivots.length ↪ Fin columns.length :=
    ⟨fun j => ⟨pivots[j.val].2, (valid _ (List.getElem_mem j.isLt)).2⟩,
      fun _ _ h => pivots_col_injective source pivots nonzero (congrArg Fin.val h)⟩
  have submatrix : A.submatrix rows cols = tableMatrix pivots.length (pivotMatrix source pivots) := by
    ext i j
    rw [pivotMatrix_entry]
    rfl
  have nonsingular : (A.submatrix rows cols).det ≠ 0 := submatrix.symm ▸ nonzero
  refine ⟨rows, cols, fun _ => ⟨rfl, rfl⟩,
    fun i => (valid _ (List.getElem_mem i.isLt)).1, nonsingular, ?_⟩
  intro i hi
  apply row_span_of_maximal_minor A rows cols i nonsingular
  intro j
  let p : Pivot := (i.val, j.val)
  let larger := pivots ++ [p]
  let e : Fin (pivots.length + 1) ≃ Fin larger.length := finCongr (by simp [larger])
  have coordinates (k : Fin (pivots.length + 1)) :
      ((Fin.snoc (α := fun _ => Fin m) rows i k).val, (Fin.snoc (α := fun _ => Fin columns.length) cols j k).val) = larger[(e k).val] := by
    have eq := get_pivot_append pivots p k
    change larger[(e k).val] = _ at eq
    rw [eq]
    refine Fin.lastCases ?_ (fun a => ?_) k
    · simp only [Fin.snoc_last, p]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
  have same : A.submatrix (Fin.snoc (α := fun _ => Fin m) rows i) (Fin.snoc (α := fun _ => Fin columns.length) cols j) =
      (tableMatrix larger.length (pivotMatrix source larger)).submatrix e e := by
    ext a b
    change tableEntry source (Fin.snoc (α := fun _ => Fin m) rows i a).val
      (Fin.snoc (α := fun _ => Fin columns.length) cols j b).val =
        tableMatrix larger.length (pivotMatrix source larger) (e a) (e b)
    rw [pivotMatrix_entry, ← coordinates a, ← coordinates b]
  rw [same, Matrix.det_submatrix_equiv_self]
  exact maximal i.val hi j.val j.isLt

end

end TFNP.LinearSystem
