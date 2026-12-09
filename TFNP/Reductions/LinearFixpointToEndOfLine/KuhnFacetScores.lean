module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnLabels
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orienting a labeled simplex

The signed minor of the color indicator matrix records the ordered
colors of the omitted-vertex facet. A repeated color makes two equal
columns in the full matrix. Its zero determinant forces the two path
facets to have opposite signs.
-/

namespace TFNP.Kuhn

open scoped Matrix BigOperators

@[expose] public section

def Labeling.facetMinor {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) :
    Matrix (Fin n) (Fin n) Int :=
  Matrix.of fun c j => if labels (omitted.succAbove j) = c.castSucc then 1 else 0

def Labeling.facetScore {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) : Int :=
  (-1)^omitted.val * (labels.facetMinor omitted).det

private def columnColors {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (fits : ∀ j : Fin n, labels (omitted.succAbove j) ≠ Fin.last n) (j : Fin n) : Fin n :=
  ⟨(labels (omitted.succAbove j)).val, by
    have bound := (labels (omitted.succAbove j)).isLt
    have neq : (labels (omitted.succAbove j)).val ≠ n := fun h => fits j (Fin.ext h)
    omega⟩

private theorem columnColors_castSucc {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (fits : ∀ j : Fin n, labels (omitted.succAbove j) ≠ Fin.last n) (j : Fin n) :
    (columnColors labels omitted fits j).castSucc = labels (omitted.succAbove j) := Fin.ext rfl

theorem Labeling.usesFacet_of_columns {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (fits : ∀ j : Fin n, labels (omitted.succAbove j) ≠ Fin.last n)
    (different : Function.Injective (fun j : Fin n => labels (omitted.succAbove j))) :
    labels.UsesFacet omitted := by
  let colors := columnColors labels omitted fits
  have injective (i j : Fin n) (same : colors i = colors j) : i = j := by
    apply different
    change labels (omitted.succAbove i) = labels (omitted.succAbove j)
    rw [← columnColors_castSucc labels omitted fits i, ← columnColors_castSucc labels omitted fits j]
    exact congrArg Fin.castSucc same
  have onto : Function.Surjective colors := Finite.injective_iff_surjective.mp injective
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    exact fits j'
  · intro c
    obtain ⟨j, label⟩ := onto c
    refine ⟨omitted.succAbove j, ⟨Fin.succAbove_ne _ _, ?_⟩, ?_⟩
    · rw [← columnColors_castSucc labels omitted fits]
      exact congrArg Fin.castSucc label
    · intro k ⟨hk, kLabel⟩
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      have same : labels (omitted.succAbove k') = labels (omitted.succAbove j) := by
        rw [kLabel, ← columnColors_castSucc labels omitted fits j]
        exact congrArg Fin.castSucc label.symm
      exact congrArg (Fin.succAbove omitted) (different same)

theorem Labeling.usesFacet_of_minor_ne_zero {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (nonzero : (labels.facetMinor omitted).det ≠ 0) : labels.UsesFacet omitted := by
  apply usesFacet_of_columns
  · intro j equal
    apply nonzero
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro c
    have unequal : labels (omitted.succAbove j) ≠ c.castSucc := by
      rw [equal]
      exact fun h => (Nat.ne_of_lt c.isLt) ((congrArg Fin.val h).symm)
    simp [facetMinor, unequal]
  · intro j k equal
    by_contra h
    apply nonzero
    apply Matrix.det_zero_of_column_eq h
    intro c
    simp only [facetMinor, Matrix.of_apply, equal]

theorem Labeling.facetColorOrder {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (used : labels.UsesFacet omitted) :
    ∃ order : Equiv.Perm (Fin n), ∀ j, (order j).castSucc = labels (omitted.succAbove j) := by
  let fits (j : Fin n) := used.1 (omitted.succAbove j) (Fin.succAbove_ne _ _)
  let colors := columnColors labels omitted fits
  have injective : Function.Injective colors := by
    intro j k equal
    let c := colors j
    obtain ⟨v, _, unique⟩ := used.2 c
    have lhs : labels (omitted.succAbove j) = c.castSucc :=
      (columnColors_castSucc labels omitted fits j).symm
    have rhs : labels (omitted.succAbove k) = c.castSucc :=
      (columnColors_castSucc labels omitted fits k).symm.trans (congrArg Fin.castSucc equal.symm)
    exact Fin.succAbove_right_injective <|
      (unique _ ⟨Fin.succAbove_ne _ _, lhs⟩).trans (unique _ ⟨Fin.succAbove_ne _ _, rhs⟩).symm
  let order := Equiv.ofBijective colors ⟨injective, Finite.injective_iff_surjective.mp injective⟩
  exact ⟨order, columnColors_castSucc labels omitted fits⟩

theorem Labeling.facetMinor_eq_sign {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (order : Equiv.Perm (Fin n)) (ordered : ∀ j, (order j).castSucc = labels (omitted.succAbove j)) :
    (labels.facetMinor omitted).det = Equiv.Perm.sign order := by
  have exactMinor : labels.facetMinor omitted = (1 : Matrix (Fin n) (Fin n) Int).submatrix id order := by
    ext c j
    change (if labels (omitted.succAbove j) = c.castSucc then 1 else 0) = _
    rw [← ordered j]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.castSucc_inj]
    change (if order j = c then (1 : Int) else 0) = if c = order j then 1 else 0
    by_cases h : order j = c
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
  rw [exactMinor, Matrix.det_permute']
  simp

theorem Labeling.facetMinor_sign {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (used : labels.UsesFacet omitted) : ∃ sign : Intˣ, (labels.facetMinor omitted).det = sign := by
  obtain ⟨order, ordered⟩ := labels.facetColorOrder omitted used
  exact ⟨Equiv.Perm.sign order, labels.facetMinor_eq_sign omitted order ordered⟩

theorem Labeling.facetScore_eq_zero {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (unused : ¬labels.UsesFacet omitted) : labels.facetScore omitted = 0 := by
  have zero : (labels.facetMinor omitted).det = 0 := by
    by_contra nonzero
    exact unused (labels.usesFacet_of_minor_ne_zero omitted nonzero)
  simp [facetScore, zero]

theorem Labeling.facetScore_nonzero {n : Nat} (labels : Labeling n) (omitted : Fin (n+1))
    (used : labels.UsesFacet omitted) : labels.facetScore omitted ≠ 0 := by
  obtain ⟨sign, eq⟩ := labels.facetMinor_sign omitted used
  rw [facetScore, eq]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) sign.ne_zero

private def augmentedColors {n : Nat} (labels : Labeling n) : Matrix (Fin (n+1)) (Fin (n+1)) Int :=
  Matrix.of fun r j => Fin.cases 1 (fun c => if labels j = c.castSucc then 1 else 0) r

theorem Labeling.duplicate_facet_scores_sum {n : Nat} (labels : Labeling n) (i j : Fin (n+1))
    (different : i ≠ j) (duplicate : labels i = labels j) :
    ∑ k, labels.facetScore k = 0 := by
  let A := augmentedColors labels
  have zero : A.det = 0 := by
    apply Matrix.det_zero_of_column_eq different
    intro r
    refine Fin.cases ?_ (fun c => ?_) r
    · rfl
    · change (if labels i = c.castSucc then (1 : Int) else 0) =
        if labels j = c.castSucc then 1 else 0
      rw [duplicate]
  have expansion := Matrix.det_succ_row_zero A
  rw [zero] at expansion
  calc
    _ = ∑ j : Fin (n+1), (-1 : Int)^j.val * A 0 j * (A.submatrix Fin.succ j.succAbove).det := by
      apply Finset.sum_congr rfl
      intro k _
      have rowZero : A 0 k = 1 := rfl
      have keep : A.submatrix Fin.succ k.succAbove = labels.facetMinor k := by
        ext c j
        rfl
      rw [rowZero, keep, mul_one]
      rfl
    _ = _ := expansion.symm

/-- An interior path node has one positively and one negatively signed
colorful facet. The sum is the Laplace expansion along the constant row
of a matrix with two identical columns. -/
theorem Labeling.uses_other_facet_opposite {n : Nat} (labels : Labeling n) (i : Fin (n+1))
    (used : labels.UsesFacet i) (dup : labels i ≠ Fin.last n) :
    ∃ j, j ≠ i ∧ (∀ k, labels.UsesFacet k ↔ k = i ∨ k = j) ∧
      labels.facetScore j = -labels.facetScore i := by
  obtain ⟨j, different, same, exactly, _⟩ := labels.uses_other_facet i used dup
  have total := labels.duplicate_facet_scores_sum i j different.symm same.symm
  have onlyUsed : ∑ k ∈ ({i,j} : Finset (Fin (n+1))), labels.facetScore k =
      ∑ k : Fin (n+1), labels.facetScore k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ outside
    have unused : ¬labels.UsesFacet k := by
      intro h
      exact outside (by simpa only [Finset.mem_insert, Finset.mem_singleton] using (exactly k).mp h)
    exact labels.facetScore_eq_zero k unused
  rw [Finset.sum_pair different.symm, total] at onlyUsed
  exact ⟨j, different, exactly, by omega⟩

end

end TFNP.Kuhn
