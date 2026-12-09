import TFNP.Data.Finite

/-!
# Repeated partial matchings compress paths to a smaller row set

A column with `holes + k + 1` active rows connects to a column with
`holes + k` active rows. The first `holes + 1` rows use the given partial
matching and the remaining rows shift down one place. An unmatched port
between columns belongs to the supplied matching.

## References

Göös, Hollender, Jain, Maystre, Pires, Robere and Tao give this gadget in
Lemma 2 of [Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP.PathCompression

structure Matching (holes : Nat) where
  next : Fin (holes+1) → Option (Fin holes)
  prev : Fin holes → Option (Fin (holes+1))
  inverse : ∀ i j, next i = some j ↔ prev j = some i

def forward {holes : Nat} (m : Matching holes) (extra row : Nat) : Option Nat :=
  if present : row < holes+1 then (m.next ⟨row,present⟩).map Fin.val
  else if row < holes+extra+1 then some (row-1) else none

def backward {holes : Nat} (m : Matching holes) (extra row : Nat) : Option Nat :=
  if present : row < holes then (m.prev ⟨row,present⟩).map Fin.val
  else if row < holes+extra then some (row+1) else none

private theorem of_next {holes : Nat} (m : Matching holes) (row : Fin (holes+1)) (value : Nat)
    (found : (m.next row).map Fin.val = some value) :
    ∃ j : Fin holes, m.next row = some j ∧ j.val = value := by
  cases eq : m.next row with
  | none => simp [eq] at found
  | some j => exact ⟨j,rfl,by simpa only [eq,Option.map_some,Option.some.injEq] using found⟩

private theorem of_prev {holes : Nat} (m : Matching holes) (row : Fin holes) (value : Nat)
    (found : (m.prev row).map Fin.val = some value) :
    ∃ i : Fin (holes+1), m.prev row = some i ∧ i.val = value := by
  cases eq : m.prev row with
  | none => simp [eq] at found
  | some i => exact ⟨i,rfl,by simpa only [eq,Option.map_some,Option.some.injEq] using found⟩

theorem forward_backward {holes : Nat} (m : Matching holes) (extra p q : Nat)
    (edge : forward m extra p = some q) : backward m extra q = some p := by
  by_cases first : p < holes+1
  · obtain ⟨j,matched,rfl⟩ := of_next m ⟨p,first⟩ q (by simpa only [forward,dite_eq_left first] using edge)
    simp only [backward,dite_eq_left j.isLt,(m.inverse _ _).mp matched,Option.map_some]
  · by_cases present : p < holes+extra+1
    · have atNext : p-1 = q := by simpa only [forward,dite_eq_right first,present,↓reduceIte,Option.some.injEq] using edge
      have overflow : ¬q < holes := by omega
      have inside : q < holes+extra := by omega
      simp only [backward,dite_eq_right overflow,inside,↓reduceIte,Option.some.injEq]
      omega
    · simp [forward,first,present] at edge

theorem backward_forward {holes : Nat} (m : Matching holes) (extra p q : Nat)
    (edge : backward m extra q = some p) : forward m extra p = some q := by
  by_cases first : q < holes
  · obtain ⟨i,matched,rfl⟩ := of_prev m ⟨q,first⟩ p (by simpa only [backward,dite_eq_left first] using edge)
    simp only [forward,dite_eq_left i.isLt,(m.inverse _ _).mpr matched,Option.map_some]
  · by_cases present : q < holes+extra
    · have atPrev : q+1 = p := by simpa only [backward,dite_eq_right first,present,↓reduceIte,Option.some.injEq] using edge
      have overflow : ¬p < holes+1 := by omega
      have inside : p < holes+extra+1 := by omega
      simp only [forward,dite_eq_right overflow,inside,↓reduceIte,Option.some.injEq]
      omega
    · simp [backward,first,present] at edge

theorem unmatched_forward {holes : Nat} (m : Matching holes) (extra p : Nat) (inside : p < holes+extra+1)
    (unmatched : forward m extra p = none) : ∃ i : Fin (holes+1), i.val = p ∧ m.next i = none := by
  by_cases first : p < holes+1
  · refine ⟨⟨p,first⟩,rfl,?_⟩
    simpa only [forward,dite_eq_left first,Option.map_eq_none_iff] using unmatched
  · simp [forward,first,inside] at unmatched

theorem unmatched_backward {holes : Nat} (m : Matching holes) (extra q : Nat) (inside : q < holes+extra)
    (unmatched : backward m extra q = none) : ∃ j : Fin holes, j.val = q ∧ m.prev j = none := by
  by_cases first : q < holes
  · refine ⟨⟨q,first⟩,rfl,?_⟩
    simpa only [backward,dite_eq_left first,Option.map_eq_none_iff] using unmatched
  · simp [backward,first,inside] at unmatched

theorem forward_bounds {holes : Nat} (m : Matching holes) (extra p q : Nat) (edge : forward m extra p = some q) :
    p < holes+extra+1 ∧ q < holes+extra := by
  by_cases first : p < holes+1
  · obtain ⟨j,_,equal⟩ := of_next m ⟨p,first⟩ q (by simpa only [forward,dite_eq_left first] using edge)
    have within := j.isLt
    omega
  · by_cases inside : p < holes+extra+1
    · have next : p-1 = q := by simpa only [forward,dite_eq_right first,ite_eq_left inside,Option.some.injEq] using edge
      omega
    · simp [forward,first,inside] at edge

end TFNP.PathCompression
