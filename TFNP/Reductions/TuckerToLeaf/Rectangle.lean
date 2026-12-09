import Mathlib.Data.Fin.Rev
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDomain

/-!
# Kuhn simplex moves in a rectangular grid

The Kuhn simplex representation also applies to rectangular faces of the
refined Tucker box. Reflection reverses the vertex order. The two moves
that change the lower corner cross the box boundary precisely when the
omitted-vertex facet lies in the corresponding wall.
-/

namespace TFNP.Kuhn

def Simplex.InRectangle {n : Nat} (lower upper : Fin n → Int) (s : Simplex n) : Prop :=
  ∀ i, lower i ≤ s.origin i ∧ s.origin i < upper i

theorem Simplex.inRectangle_iff {n : Nat} (lower upper : Fin n → Int) (s : Simplex n) :
    s.InRectangle lower upper ↔ ∀ k i, lower i ≤ s.vertex k i ∧ s.vertex k i ≤ upper i := by
  constructor
  · intro bounds k i
    have ⟨lo, hi⟩ := bounds i
    have ⟨first, last⟩ := s.vertex_bounds k i
    exact ⟨by omega, by omega⟩
  · intro vertices i
    have lo := (vertices 0 i).1
    have hi := (vertices (Fin.last n) i).2
    simp only [vertex_zero, vertex_last] at lo hi
    exact ⟨lo, by omega⟩

def Simplex.reflectRectangle {n : Nat} (lower upper : Fin n → Int) (s : Simplex n) : Simplex n :=
  ⟨fun i => lower i + upper i - s.origin i - 1, (Fin.revPerm : Equiv.Perm (Fin n)).trans s.order⟩

theorem Simplex.reflectRectangle_vertex {n : Nat} (lower upper : Fin n → Int) (s : Simplex n)
    (k : Fin (n+1)) (i : Fin n) :
    (s.reflectRectangle lower upper).vertex k i = lower i + upper i - s.vertex k.rev i := by
  let t := s.order.symm i
  have tFits : t.val < n := t.isLt
  have kFits : k.val < n + 1 := k.isLt
  simp only [Simplex.vertex, Simplex.reflectRectangle, Equiv.symm_trans_apply, Fin.revPerm_symm]
  change lower i + upper i - s.origin i - 1 + (if t.rev.val < k.val then 1 else 0) =
    lower i + upper i - (s.origin i + if t.val < k.rev.val then 1 else 0)
  simp only [Fin.val_rev]
  split <;> split <;> omega

theorem Simplex.reflectRectangle_inRectangle {n : Nat} {lower upper : Fin n → Int} {s : Simplex n}
    (inside : s.InRectangle lower upper) : (s.reflectRectangle lower upper).InRectangle lower upper := by
  intro i
  have ⟨lo, hi⟩ := inside i
  simp only [reflectRectangle]
  omega

theorem Simplex.forward_inRectangle_iff {n : Nat} {lower upper : Fin (n+1) → Int} {s : Simplex (n+1)}
    (inside : s.InRectangle lower upper) :
    s.forward.InRectangle lower upper ↔ s.vertex (Fin.succ 0) (s.order 0) < upper (s.order 0) := by
  constructor
  · exact fun h => (h (s.order 0)).2
  · intro step i
    have ⟨lo, hi⟩ := inside i
    have nondecreasing := (s.vertex_bounds (Fin.succ 0) i).1
    refine ⟨lo.trans nondecreasing, ?_⟩
    by_cases atAxis : i = s.order 0
    · subst i
      exact step
    · have different : s.order.symm i ≠ 0 := fun h => atAxis (s.order.symm_apply_eq.mp h)
      have noStep : ¬(s.order.symm i).val < 1 := fun h => different (Fin.ext (Nat.lt_one_iff.mp h))
      simpa [Simplex.forward, Simplex.vertex, noStep] using hi

theorem Simplex.backward_inRectangle_iff {n : Nat} {lower upper : Fin (n+1) → Int} {s : Simplex (n+1)}
    (inside : s.InRectangle lower upper) :
    s.backward.InRectangle lower upper ↔ lower (s.order (Fin.last n)) < s.origin (s.order (Fin.last n)) := by
  constructor
  · intro h
    have boundary := (h (s.order (Fin.last n))).1
    simp only [Simplex.backward, Equiv.symm_apply_apply, Fin.val_last, ↓reduceIte] at boundary
    omega
  · intro step i
    have ⟨lo, hi⟩ := inside i
    change lower i ≤ s.origin i - (if (s.order.symm i).val = n then 1 else 0) ∧
      s.origin i - (if (s.order.symm i).val = n then 1 else 0) < upper i
    split
    · rename_i last
      have eq : s.order.symm i = Fin.last n := Fin.ext last
      have axis := s.order.symm_apply_eq.mp eq
      rw [← axis] at step
      omega
    · omega

theorem Simplex.forward_rectangleWall {n : Nat} {lower upper : Fin (n+1) → Int} {s : Simplex (n+1)}
    (inside : s.InRectangle lower upper) (outside : ¬s.forward.InRectangle lower upper) :
    ∀ k : Fin (n+2), k ≠ 0 → s.vertex k (s.order 0) = upper (s.order 0) := by
  intro k nonzero
  have wall := not_lt.mp (fun step => outside ((s.forward_inRectangle_iff inside).mpr step))
  have kPos : 0 < k.val := Nat.pos_of_ne_zero (fun zero => nonzero (Fin.ext zero))
  have vertexOK := (s.inRectangle_iff lower upper).mp inside k (s.order 0)
  simp only [Simplex.vertex, Equiv.symm_apply_apply, Fin.val_zero, kPos, ↓reduceIte] at vertexOK ⊢
  change upper (s.order 0) ≤ s.vertex (Fin.succ 0) (s.order 0) at wall
  simp only [Simplex.vertex, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte] at wall
  omega

theorem Simplex.backward_rectangleWall {n : Nat} {lower upper : Fin (n+1) → Int} {s : Simplex (n+1)}
    (inside : s.InRectangle lower upper) (outside : ¬s.backward.InRectangle lower upper) :
    ∀ k : Fin (n+2), k ≠ Fin.last (n+1) → s.vertex k (s.order (Fin.last n)) = lower (s.order (Fin.last n)) := by
  intro k notLast
  have wall := not_lt.mp (fun step => outside ((s.backward_inRectangle_iff inside).mpr step))
  have notStep : ¬n < k.val := by
    intro h
    exact notLast (Fin.ext (by have fits := k.isLt; simp only [Fin.val_last]; omega))
  have vertexOK := (s.inRectangle_iff lower upper).mp inside k (s.order (Fin.last n))
  simp only [Simplex.vertex, Equiv.symm_apply_apply, Fin.val_last, notStep, ↓reduceIte, add_zero] at vertexOK ⊢
  omega

end TFNP.Kuhn
