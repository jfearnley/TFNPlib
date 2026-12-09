module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Maximal nonsingular minors span their rows

A nonsingular minor can be enlarged whenever one of the selected rows is
outside the span of its current rows. The enlarged determinant detects
the residual at the appended column by the Schur complement identity.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

public section

/-- If every one-column enlargement by the given row is singular, the
original rows express that row across all columns. -/
theorem row_span_of_maximal_minor {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) (i : Fin m)
    (nonzero : (A.submatrix rows cols).det ≠ 0)
    (maximal : ∀ j, (A.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).det = 0) :
    ∃ α : Fin r → Rat, ∀ j, (A i j : Rat) = ∑ k, α k * (A (rows k) j : Rat) := by
  let Q := A.map (Int.castRingHom Rat)
  let B := Q.submatrix rows cols
  let C : Matrix (Fin 1) (Fin r) Rat := Matrix.of fun _ k => Q i (cols k)
  have bNonzero : B.det ≠ 0 := by
    have h := (Int.castRingHom Rat).map_det (A.submatrix rows cols)
    change ↑(A.submatrix rows cols).det = B.det at h
    rw [← h]
    exact_mod_cast nonzero
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (IsUnit.mk0 _ bNonzero)
  refine ⟨(C * ⅟B) 0, ?_⟩
  intro j
  let column : Matrix (Fin r) (Fin 1) Rat := Matrix.of fun k _ => Q (rows k) j
  let entry : Matrix (Fin 1) (Fin 1) Rat := Matrix.of fun _ _ => Q i j
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  have left (k : Fin r) : e (.inl k) = k.castSucc := by
    exact finSumFinEquiv_apply_left k
  have right (k : Fin 1) : e (.inr k) = Fin.last r := by
    change finSumFinEquiv (Sum.inr k : Fin r ⊕ Fin 1) = Fin.last r
    rw [show k = 0 from Subsingleton.elim _ _, finSumFinEquiv_apply_right]
    apply Fin.ext
    simp
  have blocks : Matrix.fromBlocks B column C entry =
      (Q.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).submatrix e e := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [B, left, Fin.snoc_castSucc]
    · simp [column, left, right, Fin.snoc_castSucc, Fin.snoc_last]
    · simp [C, left, right, Fin.snoc_castSucc, Fin.snoc_last]
    · simp [entry, right, Fin.snoc_last]
  have enlargedZero : (Q.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).det = 0 := by
    have h := (Int.castRingHom Rat).map_det (A.submatrix (Fin.snoc rows i) (Fin.snoc cols j))
    change ↑(A.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).det =
      (Q.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).det at h
    rw [← h, maximal j, Int.cast_zero]
  have residualZero : (entry - C * ⅟B * column).det = 0 := by
    have z := Matrix.det_fromBlocks₁₁ B column C entry
    rw [blocks, Matrix.det_submatrix_equiv_self, enlargedZero] at z
    exact (mul_eq_zero.mp z.symm).resolve_left bNonzero
  rw [Matrix.det_fin_one, Matrix.sub_apply, sub_eq_zero] at residualZero
  simp only [entry, column, Q, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply] at residualZero
  exact residualZero

end

end TFNP.LinearSystem
