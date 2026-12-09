module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDomain

/-!
# Entering the ordered simplex from its lower face

Prepend a zero coordinate to a lower-dimensional simplex and take its
step last. The last facet of the lifted simplex is the original simplex
in the face where the new coordinate is zero.
-/

namespace TFNP.Kuhn

@[expose] public section

def extendOrder {n : Nat} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr e).trans (finSuccEquiv n).symm)

@[simp] theorem extendOrder_zero {n : Nat} (e : Equiv.Perm (Fin n)) : extendOrder e 0 = 0 := by
  simp [extendOrder, Equiv.trans_apply, finSuccEquiv_zero, finSuccEquiv_symm_none]

@[simp] theorem extendOrder_succ {n : Nat} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendOrder e i.succ = (e i).succ := by
  simp [extendOrder, Equiv.trans_apply, finSuccEquiv_succ, finSuccEquiv_symm_some]

def Simplex.lift {n : Nat} (s : Simplex n) : Simplex (n+1) :=
  ⟨Fin.cases 0 s.origin, (finRotate (n+1)).trans (extendOrder s.order)⟩

@[simp] theorem Simplex.lift_origin_zero {n : Nat} (s : Simplex n) : s.lift.origin 0 = 0 := rfl

@[simp] theorem Simplex.lift_origin_succ {n : Nat} (s : Simplex n) (i : Fin n) :
    s.lift.origin i.succ = s.origin i := rfl

@[simp] theorem Simplex.lift_order_last {n : Nat} (s : Simplex n) :
    s.lift.order (Fin.last n) = 0 := by
  simp [Simplex.lift, Equiv.trans_apply]

@[simp] theorem Simplex.lift_order_castSucc {n : Nat} (s : Simplex n) (k : Fin n) :
    s.lift.order k.castSucc = (s.order k).succ := by
  change extendOrder s.order (finRotate (n+1) k.castSucc) = _
  rw [show finRotate (n+1) k.castSucc = k.succ from finRotate_of_lt k.isLt, extendOrder_succ]

@[simp] theorem Simplex.lift_order_symm_zero {n : Nat} (s : Simplex n) :
    s.lift.order.symm 0 = Fin.last n := by
  exact s.lift.order.symm_apply_eq.mpr (lift_order_last s).symm

@[simp] theorem Simplex.lift_order_symm_succ {n : Nat} (s : Simplex n) (i : Fin n) :
    s.lift.order.symm i.succ = (s.order.symm i).castSucc := by
  apply s.lift.order.symm_apply_eq.mpr
  rw [lift_order_castSucc, Equiv.apply_symm_apply]

theorem Simplex.lift_vertex_zero {n : Nat} (s : Simplex n) (k : Fin (n+1)) :
    s.lift.vertex k.castSucc 0 = 0 := by
  have outside : ¬n < k.val := by have b := k.isLt; omega
  simp [Simplex.vertex, outside]

theorem Simplex.lift_vertex_succ {n : Nat} (s : Simplex n) (k : Fin (n+1)) (i : Fin n) :
    s.lift.vertex k.castSucc i.succ = s.vertex k i := by
  simp only [Simplex.vertex, lift_origin_succ, lift_order_symm_succ, Fin.val_castSucc]

theorem Simplex.lift_injective {n : Nat} : Function.Injective (@Simplex.lift n) := by
  intro s t same
  have origins : s.origin = t.origin := by
    funext i
    exact congrArg (fun q : Simplex (n+1) => q.origin i.succ) same
  have orders : s.order = t.order := by
    ext i
    have eq := congrArg (fun q : Simplex (n+1) => q.order i.castSucc) same
    simp only [lift_order_castSucc, Fin.succ_inj] at eq
    exact congrArg Fin.val eq
  cases s
  cases t
  exact congrArg₂ Simplex.mk origins orders

theorem Simplex.lift_inChamber {n : Nat} {side : Int} (s : Simplex n) (positive : 0 < side)
    (h : s.InChamber side) : s.lift.InChamber side := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [lift_origin_succ] using h.lower j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [lift_origin_zero] using positive
    · simpa only [lift_origin_succ] using h.upper j
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        exact le_rfl
      · intro _
        simpa only [lift_origin_zero, lift_origin_succ] using h.lower b
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro outside
        have hi := Fin.val_le_of_le outside
        simp [Fin.val_succ] at hi
      · intro ordered
        simpa only [lift_origin_succ] using h.sorted (Fin.succ_le_succ_iff.mp ordered)
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro outside
        exact False.elim ((lt_irrefl _) outside)
      · intro _ _
        rw [lift_order_symm_succ, lift_order_symm_zero]
        exact (s.order.symm b).isLt
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro outside
        exact False.elim (not_lt_of_ge (Fin.zero_le a.succ) outside)
      · intro before tied
        rw [lift_order_symm_succ, lift_order_symm_succ]
        exact h.tiedOrder (Fin.succ_lt_succ_iff.mp before) tied

theorem Simplex.lowerFacet_last {n : Nat} {side : Int} (s : Simplex (n+1)) (inDomain : s.InChamber side)
    (omitted : Fin (n+2)) (lower : ∀ k, k ≠ omitted → s.vertex k 0 = 0) :
    omitted = Fin.last (n+1) ∧ s.origin 0 = 0 ∧ s.order (Fin.last n) = 0 := by
  have last : omitted = Fin.last (n+1) := by
    by_contra notLast
    have atLast := lower (Fin.last (n+1)) (fun h => notLast h.symm)
    rw [vertex_last] at atLast
    have nonnegative := inDomain.lower 0
    omega
  have origin : s.origin 0 = 0 := by
    have atZero := lower 0 (by
      rw [last]
      intro eq
      have values := congrArg Fin.val eq
      simp at values)
    simpa only [vertex_zero] using atZero
  let k := (Fin.last n).castSucc
  have cut : s.vertex k 0 = 0 := lower k (by
    rw [last]
    intro eq
    have values := congrArg Fin.val eq
    change n = n+1 at values
    omega)
  change s.origin 0 + (if (s.order.symm 0).val < n then 1 else 0) = 0 at cut
  rw [origin] at cut
  have upper := (s.order.symm 0).isLt
  have position : s.order.symm 0 = Fin.last n := by
    apply Fin.ext
    change (s.order.symm 0).val = n
    split at cut <;> omega
  refine ⟨last, origin, ?_⟩
  rw [← position, Equiv.apply_symm_apply]

def dropZeroOrder {n : Nat} (order : Equiv.Perm (Fin (n+1))) (fixed : order 0 = 0) :
    Equiv.Perm (Fin n) where
  toFun j := (order j.succ).pred (fun h => Fin.succ_ne_zero j (order.injective (h.trans fixed.symm)))
  invFun j := (order.symm j.succ).pred (fun h => Fin.succ_ne_zero j (by rw [← order.apply_symm_apply j.succ, h, fixed]))
  left_inv j := by
    apply Fin.succ_injective n
    rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
  right_inv j := by
    apply Fin.succ_injective n
    rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply]

theorem dropZeroOrder_succ {n : Nat} (order : Equiv.Perm (Fin (n+1))) (fixed : order 0 = 0) (i : Fin n) :
    (dropZeroOrder order fixed i).succ = order i.succ := by
  have nz : order i.succ ≠ 0 := fun h => Fin.succ_ne_zero i (order.injective (h.trans fixed.symm))
  change ((order i.succ).pred nz).succ = _
  exact Fin.succ_pred _ nz

theorem rotatedZero {n : Nat} (s : Simplex (n+1)) (last : s.order (Fin.last n) = 0) :
    ((finRotate (n+1)).symm.trans s.order) 0 = 0 := by
  rw [Equiv.trans_apply, show (finRotate (n+1)).symm 0 = Fin.last n from
    (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm, last]

/-- Remove the first axis from a simplex at the lower face. -/
def Simplex.restrictLower {n : Nat} (s : Simplex (n+1)) (last : s.order (Fin.last n) = 0) : Simplex n :=
  ⟨fun j => s.origin j.succ,
    dropZeroOrder ((finRotate (n+1)).symm.trans s.order) (rotatedZero s last)⟩

theorem Simplex.lift_restrictLower {n : Nat} (s : Simplex (n+1))
    (zero : s.origin 0 = 0) (last : s.order (Fin.last n) = 0) :
    (s.restrictLower last).lift = s := by
  cases s with
  | mk origin order =>
    have origins : (Simplex.lift (Simplex.restrictLower ⟨origin, order⟩ last)).origin = origin := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact zero.symm
      · rfl
    have orders : (Simplex.lift (Simplex.restrictLower ⟨origin, order⟩ last)).order = order := by
      apply Equiv.ext
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [lift_order_last]
        exact last.symm
      · rw [lift_order_castSucc]
        change (dropZeroOrder ((finRotate (n+1)).symm.trans order) (rotatedZero ⟨origin, order⟩ last) i).succ = order i.castSucc
        rw [dropZeroOrder_succ, Equiv.trans_apply]
        have move : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
        rw [← move, Equiv.symm_apply_apply]
    exact congrArg₂ Simplex.mk origins orders

/-- A simplex with a facet on the lower side comes from the lifted simplex
of that face. This gives a local inverse to the dimension-changing move. -/
theorem Simplex.lowerFacet_is_lift {n : Nat} {side : Int} (s : Simplex (n+1)) (inDomain : s.InChamber side)
    (omitted : Fin (n+2)) (lower : ∀ k, k ≠ omitted → s.vertex k 0 = 0) :
    ∃ low : Simplex n, low.InChamber side ∧ low.lift = s ∧ omitted = Fin.last (n+1) := by
  obtain ⟨atLast, zero, last⟩ := s.lowerFacet_last inDomain omitted lower
  let low := s.restrictLower last
  have lifts : low.lift = s := s.lift_restrictLower zero last
  refine ⟨low, (Simplex.inChamber_iff side low).mpr ?_, lifts, atLast⟩
  intro k
  have high := (Simplex.inChamber_iff side s).mp inDomain k.castSucc
  rw [← lifts] at high
  refine ⟨fun i => ?_, fun i => ?_, fun i j ordered => ?_⟩
  · simpa only [lift_vertex_succ] using high.lower i.succ
  · simpa only [lift_vertex_succ] using high.upper i.succ
  · simpa only [lift_vertex_succ] using high.sorted (Fin.succ_le_succ_iff.mpr ordered)


end

end TFNP.Kuhn
