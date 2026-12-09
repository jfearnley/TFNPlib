module

public import TFNP.Reductions.LinearFixpointToEndOfLine.LinearSystem
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Existence of a nonsingular pivot basis

Choose independent rows from the designated constraints and choose columns
from the resulting full-row-rank matrix. These statements characterize
what an executable elimination procedure needs to return.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

public section

private theorem selectedBasis {ι V : Type} [Finite ι] [AddCommGroup V] [Module Rat V] (v : ι → V) :
    ∃ k, ∃ select : Fin k ↪ ι, LinearIndependent Rat (v ∘ select) ∧
      Submodule.span Rat (Set.range (v ∘ select)) = Submodule.span Rat (Set.range v) := by
  classical
  obtain ⟨t, subset, spanning, independent⟩ := exists_linearIndependent Rat (Set.range v)
  let _ : Fintype t := ((Set.finite_range v).subset subset).fintype
  let e := (Fintype.equivFin t).symm
  have witnesses (x : t) : ∃ i, v i = x := subset x.property
  choose pick correct using witnesses
  have pickInjective : Function.Injective pick := by
    intro a b equal
    apply Subtype.ext
    exact (correct a).symm.trans ((congrArg v equal).trans (correct b))
  let select : Fin (Fintype.card t) ↪ ι := ⟨pick ∘ e, pickInjective.comp e.injective⟩
  have represents : v ∘ select = Subtype.val ∘ e := funext fun k => correct (e k)
  refine ⟨_, select, ?_, ?_⟩
  · rw [represents]
    exact independent.comp _ e.injective
  · rw [represents]
    have range : Set.range (Subtype.val ∘ e) = t := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact (e k).property
      · intro hx
        obtain ⟨k, eq⟩ := e.surjective ⟨x, hx⟩
        exact ⟨k, congrArg Subtype.val eq⟩
    simpa only [range] using spanning

private theorem pivotColumns {r n : Nat} (A : Matrix (Fin r) (Fin n) Rat)
    (rowIndependent : LinearIndependent Rat A.row) :
    ∃ cols : Fin r ↪ Fin n, (A.submatrix id cols).det ≠ 0 := by
  obtain ⟨k, cols, independent, spanning⟩ := selectedBasis A.col
  have size : k = r := by
    calc
      k = Module.finrank Rat (Submodule.span Rat (Set.range (A.col ∘ cols))) := by
        simpa only [Fintype.card_fin, Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp independent)
      _ = Module.finrank Rat (Submodule.span Rat (Set.range A.col)) := by rw [spanning]
      _ = A.rank := A.rank_eq_finrank_span_cols.symm
      _ = r := by simpa only [Fintype.card_fin] using rowIndependent.rank_matrix
  subst k
  have selected : LinearIndependent Rat (A.submatrix id cols).col := independent
  have unit := Matrix.linearIndependent_col_iff_isUnit.mp selected
  exact ⟨cols, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit)⟩

/-- Every finite family of selected constraints has a spanning family of
original rows and a square nonsingular integer submatrix on those rows. -/
theorem exists_pivot_basis {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (selected : Fin m → Prop) :
    ∃ r ≤ n, ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      (A.submatrix rows cols).det ≠ 0 ∧ (∀ k, selected (rows k)) ∧
        ∀ i, selected i → ∃ α : Fin r → Rat, ∀ j, (A i j : Rat) = ∑ k, α k * (A (rows k) j : Rat) := by
  let v : {i : Fin m // selected i} → Fin n → Rat := fun i j => (A i.val j : Rat)
  obtain ⟨r, select, independent, spans⟩ := selectedBasis v
  let rows : Fin r ↪ Fin m := select.trans (Function.Embedding.subtype selected)
  let B := (A.submatrix rows id).map (Int.castRingHom Rat)
  have bIndependent : LinearIndependent Rat B.row := independent
  obtain ⟨cols, det⟩ := pivotColumns B bIndependent
  have size : r ≤ n := by
    simpa only [Fintype.card_fin, Module.finrank_pi] using bIndependent.fintype_card_le_finrank
  have detInteger : (A.submatrix rows cols).det ≠ 0 := by
    have computed := (Int.castRingHom Rat).map_det (A.submatrix rows cols)
    change ((A.submatrix rows cols).det : Rat) = (B.submatrix id cols).det at computed
    exact_mod_cast (computed.symm ▸ det)
  refine ⟨r, size, rows, cols, detInteger, fun k => (select k).property, ?_⟩
  intro i hi
  have member : (fun j => (A i j : Rat)) ∈ Submodule.span Rat (Set.range B.row) := by
    change _ ∈ Submodule.span Rat (Set.range (v ∘ select))
    rw [spans]
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [← range_vecMulLinear] at member
  obtain ⟨α, exactRow⟩ := member
  refine ⟨α, ?_⟩
  intro j
  exact (congrFun exactRow j).symm

end

end TFNP.LinearSystem
