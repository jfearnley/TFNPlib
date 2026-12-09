import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyCheck

/-!
# Grid neighbors on validated list keys

A used facet either crosses to a chamber cell or returns to its
lower-dimensional restriction. The backward move needs an explicit
guard because subtraction on natural coordinates saturates at zero.
-/

namespace TFNP.Kuhn

def GridKey.canCross (key : GridKey) (omitted : Nat) : Bool :=
  omitted != key.origin.length || 0 < key.origin[key.order.getLastD 0]?.getD 0

def GridKey.partner (input : GridKey × Nat × Nat × Option Nat) : GridKey :=
  let (key,height,side,port) := input
  match port with
  | none => key.lift
  | some omitted =>
    let next := (GridKey.cross (key,omitted)).1
    if key.canCross omitted && GridKey.check (next,height,side) then next
    else key.restrictLower

private theorem cross_cell_key {height n : Nat} {side : Int} (s : Simplex (n+1)) (bound : n+1 ≤ height)
    (domain : s.InChamber side) (k : Fin (n+2)) (inside : (s.cross k).1.InChamber side) :
    (GridKey.cross ((⟨n+1,bound,s,domain⟩ : GridCell height side).key,k.val)).1 =
      (⟨n+1,bound,(s.cross k).1,inside⟩ : GridCell height side).key := by
  revert inside
  let base : GridCell height side := ⟨n+1,bound,s,domain⟩
  have length : base.key.origin.length = n+1 := List.length_ofFn
  change ∀ inside : (s.cross k).1.InChamber side,
    (if k.val == 0 then (base.key.forward,base.key.origin.length)
      else if k.val == base.key.origin.length then (base.key.backward,0)
      else (GridKey.exchange (base.key,k.val-1,k.val),k.val)).1 =
      (⟨n+1,bound,(s.cross k).1,inside⟩ : GridCell height side).key
  rw [length]
  by_cases first : k = 0
  · subst k
    rw [s.cross_zero]
    intro inside
    exact GridCell.key_forward s bound domain inside
  by_cases last : k = Fin.last (n+1)
  · subst k
    rw [s.cross_last]
    intro inside
    have nz : (n+1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero n)
    simpa only [Fin.val_last, nz, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] using GridCell.key_backward s bound domain inside
  rw [s.cross_middle k first last]
  intro inside
  have nz : (k.val == 0) = false := beq_eq_false_iff_ne.mpr (fun h => first (Fin.ext h))
  have never : (k.val == n+1) = false := beq_eq_false_iff_ne.mpr (fun h => last (Fin.ext h))
  simp only [nz,never,Bool.false_eq_true,↓reduceIte]
  exact GridCell.key_exchange s bound domain (k.pred first) (k.castPred last) inside

private theorem key_lastOrigin {height n : Nat} {side : Int} (s : Simplex (n+1))
    (bound : n+1 ≤ height) (domain : s.InChamber side) :
    let key := (⟨n+1,bound,s,domain⟩ : GridCell height side).key
    key.origin[key.order.getLastD 0]?.getD 0 = (s.origin (s.order (Fin.last n))).toNat := by
  intro key
  have lastIndex : key.order.getLastD 0 = (s.order (Fin.last n)).val := by
    change (List.ofFn fun i => (s.order i).val).getLastD 0 = _
    rw [List.ofFn_succ_last]
    simp
  rw [lastIndex]
  change (List.ofFn fun i => (s.origin i).toNat)[(s.order (Fin.last n)).val]?.getD 0 = _
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using (s.order (Fin.last n)).isLt),
    Option.getD_some, List.getElem_ofFn]

private theorem canCross_true {height n : Nat} {side : Int} (s : Simplex (n+1)) (bound : n+1 ≤ height)
    (domain : s.InChamber side) (k : Fin (n+2)) (inside : (s.cross k).1.InChamber side) :
    (⟨n+1,bound,s,domain⟩ : GridCell height side).key.canCross k.val = true := by
  let key := (⟨n+1,bound,s,domain⟩ : GridCell height side).key
  have length : key.origin.length = n+1 := List.length_ofFn
  change (k.val != key.origin.length || decide (0 < key.origin[key.order.getLastD 0]?.getD 0)) = true
  rw [length, key_lastOrigin s bound domain]
  by_cases last : k = Fin.last (n+1)
  · rw [last, s.cross_last] at inside
    have positive := inside.lower (s.order (Fin.last n))
    change 0 ≤ s.origin (s.order (Fin.last n)) -
      (if (s.order.symm (s.order (Fin.last n))).val = n then 1 else 0) at positive
    simp only [Equiv.symm_apply_apply, Fin.val_last, ↓reduceIte] at positive
    have asNat : 0 < (s.origin (s.order (Fin.last n))).toNat := by omega
    simp [last, asNat]
  · have different : k.val ≠ n+1 := fun h => last (Fin.ext h)
    simp [different]

theorem GridKey.partner_facet_correct {height side n : Nat} (family : ColorFamily height side)
    (s : Simplex (n+1)) (bound : n+1 ≤ height) (domain : s.InChamber side)
    (k : Fin (n+2)) (used : (s.labels (family.color (n+1) bound)).UsesFacet k) :
    GridKey.partner ((⟨n+1,bound,s,domain⟩ : GridCell height side).key,height,side,some k.val) =
      (GridCell.crossRef family bound s domain k used).cell.key := by
  let base : GridCell height side := ⟨n+1,bound,s,domain⟩
  by_cases inside : (s.cross k).1.InChamber (side : Int)
  · rw [GridCell.crossRef_inside family bound s domain k used inside]
    let next : GridCell height side := ⟨n+1,bound,(s.cross k).1,inside⟩
    have cross := cross_cell_key s bound domain k inside
    have valid : GridKey.check (next.key,height,side) = true := by
      apply (GridKey.check_spec ..).mpr
      rw [next.decode_key]
      rfl
    change (if base.key.canCross k.val && GridKey.check ((GridKey.cross (base.key,k.val)).1,height,side)
      then (GridKey.cross (base.key,k.val)).1 else base.key.restrictLower) = next.key
    rw [show _ = next.key from cross, valid, canCross_true s bound domain k inside]
    rfl
  · obtain ⟨low, lowDomain, lifted, last⟩ :=
      s.cross_outside_is_lift domain (family.proper _ bound) k used inside
    rw [GridCell.crossRef_outside family bound low lowDomain s domain k used inside lifted]
    have index := s.cross_outside_order domain (family.proper _ bound) k used inside
    have zero : s.origin (s.order (Fin.last n)) = 0 := by rw [index, ← lifted, Simplex.lift_origin_zero]
    have rejected : base.key.canCross k.val = false := by
      change (k.val != base.key.origin.length || decide (0 < base.key.origin[base.key.order.getLastD 0]?.getD 0)) = false
      rw [key_lastOrigin s bound domain, zero, last, show base.key.origin.length = n+1 from List.length_ofFn]
      simp
    let below : GridCell height side := ⟨n,by omega,low,lowDomain⟩
    have sidePos : (0 : Int) < side := by
      have lt := domain.upper (0 : Fin (n+1))
      rw [← lifted, Simplex.lift_origin_zero] at lt
      exact lt
    have sameKey (t : Simplex (n+1)) (dt : t.InChamber (side : Int)) (same : low.lift = t) :
        below.key.lift = (⟨n+1,bound,t,dt⟩ : GridCell height side).key := by
      subst t
      exact GridCell.key_lift low bound lowDomain sidePos
    have lifts : below.key.lift = base.key := sameKey s domain lifted
    change (if base.key.canCross k.val && _ then _ else base.key.restrictLower) = below.key
    rw [rejected, Bool.false_and]
    change base.key.restrictLower = below.key
    rw [← lifts, GridKey.restrictLower_lift]

ptime_compile GridKey.partner

end TFNP.Kuhn
