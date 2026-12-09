module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSimplex

/-!
# Ordered simplex cells

The ordered simplex uses cumulative coordinates. Its integer-grid
triangulation keeps precisely the Kuhn cells whose lower corner is
ordered and whose tied coordinates increase from right to left.
-/

namespace TFNP.Kuhn

@[expose] public section

structure InOrderedSimplex {n : Nat} (side : Int) (point : Fin n → Int) : Prop where
  lower : ∀ j, 0 ≤ point j
  upper : ∀ j, point j ≤ side
  sorted : Monotone point

structure Simplex.InChamber {n : Nat} (side : Int) (s : Simplex n) : Prop where
  lower : ∀ j, 0 ≤ s.origin j
  upper : ∀ j, s.origin j < side
  sorted : Monotone s.origin
  tiedOrder : ∀ {i j : Fin n}, i < j → s.origin i = s.origin j → s.order.symm j < s.order.symm i

@[simp] theorem Simplex.vertex_zero {n : Nat} (s : Simplex n) (j : Fin n) :
    s.vertex 0 j = s.origin j := by
  change s.origin j + (if (s.order.symm j).val < 0 then 1 else 0) = s.origin j
  simp

@[simp] theorem Simplex.vertex_last {n : Nat} (s : Simplex n) (j : Fin n) :
    s.vertex (Fin.last n) j = s.origin j + 1 := by
  change s.origin j + (if (s.order.symm j).val < n then 1 else 0) = s.origin j + 1
  rw [ite_eq_left (s.order.symm j).isLt]

theorem Simplex.vertex_bounds {n : Nat} (s : Simplex n) (k : Fin (n+1)) (i : Fin n) :
    s.origin i ≤ s.vertex k i ∧ s.vertex k i ≤ s.origin i + 1 := by
  unfold Simplex.vertex
  split <;> omega

theorem Simplex.vertex_mono {n : Nat} (s : Simplex n) (i : Fin n) :
    Monotone (fun k => s.vertex k i) := by
  intro k l ordered
  have h : k.val ≤ l.val := ordered
  change s.origin i + (if (s.order.symm i).val < k.val then 1 else 0) ≤
    s.origin i + (if (s.order.symm i).val < l.val then 1 else 0)
  split <;> split <;> omega

/-- A local condition on the corner and the step permutation certifies
that all the lattice vertices are in the ordered simplex. -/
theorem Simplex.inChamber_iff {n : Nat} (side : Int) (s : Simplex n) :
    s.InChamber side ↔ ∀ k, InOrderedSimplex side (s.vertex k) := by
  constructor
  · intro h k
    refine ⟨fun i => (h.lower i).trans (s.vertex_bounds k i).1, ?_, ?_⟩
    · intro i
      have within := h.upper i
      have bound := (s.vertex_bounds k i).2
      omega
    · intro i j ordered
      by_cases same : i = j
      · subst j
        exact le_rfl
      have before : i < j := lt_of_le_of_ne ordered same
      by_cases equal : s.origin i = s.origin j
      · have steps := h.tiedOrder before equal
        have stepLess : (s.order.symm j).val < (s.order.symm i).val := steps
        change s.origin i + (if (s.order.symm i).val < k.val then 1 else 0) ≤
          s.origin j + (if (s.order.symm j).val < k.val then 1 else 0)
        split <;> split <;> omega
      · have strict := lt_of_le_of_ne (h.sorted ordered) equal
        have lo := (s.vertex_bounds k j).1
        have hi := (s.vertex_bounds k i).2
        omega
  · intro h
    have atZero := h 0
    have atLast := h (Fin.last n)
    refine ⟨fun j => by simpa only [Simplex.vertex_zero] using atZero.lower j, ?_, ?_, ?_⟩
    · intro j
      have upper := atLast.upper j
      rw [Simplex.vertex_last] at upper
      omega
    · intro i j le
      simpa only [Simplex.vertex_zero] using atZero.sorted le
    · intro i j before equal
      by_contra! bad
      change (s.order.symm i).val ≤ (s.order.symm j).val at bad
      have different : s.order.symm i ≠ s.order.symm j := fun eq => before.ne (s.order.symm.injective eq)
      have strict : (s.order.symm i).val < (s.order.symm j).val :=
        lt_of_le_of_ne bad (fun eq => different (Fin.ext eq))
      let k := (s.order.symm i).succ
      have badVertex := (h k).sorted before.le
      change s.origin i + (if (s.order.symm i).val < (s.order.symm i).val + 1 then 1 else 0) ≤
        s.origin j + (if (s.order.symm j).val < (s.order.symm i).val + 1 then 1 else 0) at badVertex
      have notSecond : ¬(s.order.symm j).val < (s.order.symm i).val + 1 := by omega
      rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right notSecond] at badVertex
      omega

end

end TFNP.Kuhn
