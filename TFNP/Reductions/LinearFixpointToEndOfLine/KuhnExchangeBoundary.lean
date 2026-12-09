module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnWeights

/-!
# The diagonal boundary of the ordered simplex

Exchanging consecutive steps keeps the common facet. The new simplex
can leave the domain only when the steps separate equal adjacent
coordinates. On the shared facet those coordinates remain equal.
-/

namespace TFNP.Kuhn

@[expose] public section

private theorem swap_lt_of_next {n : Nat} (a b x y : Fin n) (next : b.val = a.val+1)
    (ordered : x < y) (other : x ≠ a ∨ y ≠ b) :
    Equiv.swap a b x < Equiv.swap a b y := by
  have orderedVal : x.val < y.val := ordered
  by_cases xa : x = a
  · subst x
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt ordered) (other.resolve_left (not_not_intro rfl))]
    change b.val < y.val
    have yb := fun h => other.resolve_left (not_not_intro rfl) (Fin.ext h)
    omega
  by_cases xb : x = b
  · subst x
    have ya : y ≠ a := by
      intro eq
      subst y
      omega
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ya (ne_of_gt ordered)]
    change a.val < y.val
    omega
  rw [Equiv.swap_apply_of_ne_of_ne xa xb]
  by_cases ya : y = a
  · subst y
    rw [Equiv.swap_apply_left]
    change x.val < b.val
    omega
  by_cases yb : y = b
  · subst y
    rw [Equiv.swap_apply_right]
    change x.val < a.val
    have different : x.val ≠ a.val := fun h => xa (Fin.ext h)
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ya yb]
  exact ordered

theorem Simplex.exchange_inChamber_of_unequal {n : Nat} {side : Int} (s : Simplex n)
    (domain : s.InChamber side) (i j : Fin n) (next : j.val = i.val+1)
    (different : s.origin (s.order i) ≠ s.origin (s.order j)) :
    (s.exchange i j).InChamber side := by
  refine ⟨domain.lower, domain.upper, domain.sorted, ?_⟩
  intro l r ordered equal
  have before := domain.tiedOrder ordered equal
  change Equiv.swap i j (s.order.symm r) < Equiv.swap i j (s.order.symm l)
  refine swap_lt_of_next i j _ _ next before ?_
  by_contra! bad
  apply different
  have hr : r = s.order i := s.order.symm_apply_eq.mp bad.1
  have hl : l = s.order j := s.order.symm_apply_eq.mp bad.2
  exact (hr ▸ hl ▸ equal).symm

theorem Simplex.exchange_diagonalFacet {n : Nat} {side : Int} (s : Simplex n)
    (domain : s.InChamber side) (i j : Fin n) (next : j.val = i.val+1)
    (outside : ¬ (s.exchange i j).InChamber side) :
    ∃ axis : Fin n, 0 < axis.val ∧
      ∀ k, k ≠ j.castSucc → weight (s.vertex k) axis = 0 := by
  let a := s.order i
  let b := s.order j
  have tied : s.origin a = s.origin b := by
    by_contra different
    exact outside (s.exchange_inChamber_of_unequal domain i j next different)
  have distinct : a ≠ b := fun eq => by
    have equal := congrArg Fin.val (s.order.injective eq)
    omega
  have axisOrder : b < a := by
    rcases lt_or_gt_of_ne distinct with ab | ba
    · have step := domain.tiedOrder ab tied
      rw [show s.order.symm b = j from s.order.symm_apply_apply j,
        show s.order.symm a = i from s.order.symm_apply_apply i] at step
      have below : j.val < i.val := step
      omega
    · exact ba
  have consecutive : a.val = b.val+1 := by
    have axisOrderVal : b.val < a.val := axisOrder
    by_contra different
    let t : Fin n := ⟨b.val+1, by have aBound := a.isLt; omega⟩
    have bt : b < t := Nat.lt_succ_self _
    have ta : t < a := by change b.val+1 < a.val; omega
    have teq : s.origin t = s.origin a :=
      le_antisymm (domain.sorted ta.le) (tied.trans_le (domain.sorted bt.le))
    have left := domain.tiedOrder bt (tied.symm.trans teq.symm)
    have right := domain.tiedOrder ta teq
    rw [show s.order.symm b = j from s.order.symm_apply_apply j] at left
    rw [show s.order.symm a = i from s.order.symm_apply_apply i] at right
    change (s.order.symm t).val < j.val at left
    change i.val < (s.order.symm t).val at right
    omega
  refine ⟨a, by omega, ?_⟩
  intro k other
  have cut : k.val ≠ j.val := fun h => other (Fin.ext h)
  have flag : i.val < k.val ↔ j.val < k.val := by omega
  have equal : s.vertex k a = s.vertex k b := by
    simp only [Simplex.vertex, show s.order.symm a = i from s.order.symm_apply_apply i,
      show s.order.symm b = j from s.order.symm_apply_apply j, flag, tied]
  unfold weight
  have preceding : prefixCoordinate (s.vertex k) a.val = s.vertex k b := by
    rw [consecutive, prefixCoordinate_succ _ b.isLt]
  rw [prefixCoordinate_succ _ a.isLt, preceding]
  exact sub_eq_zero.mpr equal

end

end TFNP.Kuhn
