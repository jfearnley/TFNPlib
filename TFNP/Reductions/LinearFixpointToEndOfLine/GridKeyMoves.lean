import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyVertex

/-!
# Grid-cell moves on natural-coordinate lists

The list routines mirror changing the step order, shifting the corner,
and lifting a lower face. The geometry proofs identify their outputs
with the corresponding chamber cells.
-/

namespace TFNP.Kuhn

deriving instance PTime.Encoding.BinaryEncoding for GridKey

def GridKey.lift (key : GridKey) : GridKey :=
  ⟨0 :: key.origin, key.order.map (·+1) ++ [0]⟩

def GridKey.restrictLower (key : GridKey) : GridKey :=
  ⟨key.origin.tail, key.order.dropLast.map (·-1)⟩

def GridKey.forward (key : GridKey) : GridKey :=
  ⟨keyVertex (key.origin,key.order,1), key.order.tail ++ [key.order.headD 0]⟩

def GridKey.backward (key : GridKey) : GridKey :=
  let last := key.order.getLastD 0
  ⟨key.origin.zipIdx.map (fun (x,i) => x - if i == last then 1 else 0),
    last :: key.order.dropLast⟩

def GridKey.exchange (input : GridKey × Nat × Nat) : GridKey :=
  let (key,i,j) := input
  let a := key.order[i]?.getD 0
  let b := key.order[j]?.getD 0
  ⟨key.origin, key.order.zipIdx.map (fun (x,k) => if k == i then b else if k == j then a else x)⟩

theorem GridKey.restrictLower_lift (key : GridKey) : key.lift.restrictLower = key := by
  cases key with
  | mk origin order =>
    simp [GridKey.lift, GridKey.restrictLower, List.map_map, Function.comp_def]

theorem GridCell.key_lift {height n : Nat} {side : Int} (s : Simplex n) (bound : n+1 ≤ height)
    (domain : s.InChamber side) (positive : 0 < side) :
    (⟨n,Nat.le_of_succ_le bound, s, domain⟩ : GridCell height side).key.lift =
      (⟨n+1,bound, s.lift,s.lift_inChamber positive domain⟩ : GridCell height side).key := by
  have origin : 0 :: (List.ofFn fun i => (s.origin i).toNat) =
      List.ofFn (fun i : Fin (n+1) => (s.lift.origin i).toNat) := by
    rw [List.ofFn_succ]
    rfl
  have order : (List.ofFn fun i => (s.order i).val).map (·+1) ++ [0] =
      List.ofFn (fun i : Fin (n+1) => (s.lift.order i).val) := by
    rw [List.ofFn_succ_last, List.map_ofFn]
    simp only [s.lift_order_last, Fin.val_zero, s.lift_order_castSucc, Fin.val_succ]
    rfl
  exact congrArg₂ GridKey.mk origin order

theorem GridCell.key_forward {height n : Nat} {side : Int} (s : Simplex (n+1)) (bound : n+1 ≤ height)
    (domain : s.InChamber side) (inside : s.forward.InChamber side) :
    (⟨n+1,bound,s,domain⟩ : GridCell height side).key.forward = (⟨n+1,bound,s.forward,inside⟩ : GridCell height side).key := by
  let base : GridCell height side := ⟨n+1,bound,s,domain⟩
  have origin := base.keyVertex_correct (Fin.succ 0)
  change keyVertex (base.key.origin,base.key.order,1) =
    (List.ofFn fun i => (s.forward.origin i).toNat) at origin
  have order : base.key.order.tail ++ [base.key.order.headD 0] =
      List.ofFn (fun i : Fin (n+1) => (s.forward.order i).val) := by
    change (List.ofFn fun i => (s.order i).val).tail ++
      [(List.ofFn fun i => (s.order i).val).headD 0] = _
    rw [List.ofFn_succ (f := fun i => (s.order i).val), List.ofFn_succ_last]
    simp only [List.tail_cons, List.headD_cons, Simplex.forward, Equiv.trans_apply, finRotate_last]
    have step (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [step]
  exact congrArg₂ GridKey.mk origin order

theorem GridCell.key_backward {height n : Nat} {side : Int} (s : Simplex (n+1)) (bound : n+1 ≤ height)
    (domain : s.InChamber side) (inside : s.backward.InChamber side) :
    (⟨n+1,bound,s,domain⟩ : GridCell height side).key.backward =
      (⟨n+1,bound,s.backward,inside⟩ : GridCell height side).key := by
  let base : GridCell height side := ⟨n+1,bound,s,domain⟩
  have lastIndex : base.key.order.getLastD 0 = (s.order (Fin.last n)).val := by
    change (List.ofFn fun i => (s.order i).val).getLastD 0 = _
    rw [List.ofFn_succ_last]
    simp
  have origin : base.key.backward.origin = List.ofFn (fun i => (s.backward.origin i).toNat) := by
    apply List.ext_getElem
    · simp only [GridKey.backward, List.length_map, List.length_zipIdx, GridCell.key, List.length_ofFn]
      rfl
    · intro j h1 h2
      have hj : j < n+1 := by simpa only [List.length_ofFn] using h2
      let i : Fin (n+1) := ⟨j,hj⟩
      have chosen : ((s.order (Fin.last n)).val == j) = decide ((s.order.symm i).val = n) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro e
          have eq : s.order (Fin.last n) = i := Fin.ext e
          rw [← eq, Equiv.symm_apply_apply]
          rfl
        · intro e
          have eq : s.order.symm i = Fin.last n := Fin.ext e
          exact congrArg Fin.val (s.order.symm_apply_eq.mp eq).symm
      change ((base.key.origin.zipIdx.map (fun (x,i) => x-if i == base.key.order.getLastD 0 then 1 else 0))[j]'h1) = _
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, lastIndex]
      simp only [GridCell.key, List.getElem_ofFn]
      change (s.origin i).toNat - (if j == (s.order (Fin.last n)).val then 1 else 0) =
        (s.backward.origin i).toNat
      rw [show (j == (s.order (Fin.last n)).val) = ((s.order (Fin.last n)).val == j) by simp [eq_comm], chosen]
      have nonnegative : 0 ≤ s.origin i := domain.lower i
      simp only [Simplex.backward, decide_eq_true_eq]
      split <;> omega
  have order : base.key.backward.order = List.ofFn (fun i => (s.backward.order i).val) := by
    have first : (finRotate (n+1)).symm 0 = Fin.last n :=
      (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm
    have remaining (i : Fin n) : (finRotate (n+1)).symm i.succ = i.castSucc :=
      (finRotate (n+1)).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
    change base.key.order.getLastD 0 :: base.key.order.dropLast = _
    rw [lastIndex, List.ofFn_succ (f := fun i => (s.backward.order i).val)]
    simp only [Simplex.backward, Equiv.trans_apply, first, remaining]
    change _ :: (List.ofFn fun i => (s.order i).val).dropLast = _
    rw [List.ofFn_succ_last]
    simp
  exact congrArg₂ GridKey.mk origin order

theorem GridCell.key_exchange {height n : Nat} {side : Int} (s : Simplex n) (bound : n ≤ height)
    (domain : s.InChamber side) (i j : Fin n)
    (inside : (s.exchange i j).InChamber side) :
    GridKey.exchange ((⟨n,bound,s,domain⟩ : GridCell height side).key,i.val,j.val) =
      (⟨n,bound,s.exchange i j,inside⟩ : GridCell height side).key := by
  let base : GridCell height side := ⟨n,bound,s,domain⟩
  have left : base.key.order[i.val]?.getD 0 = (s.order i).val := by
    change (List.ofFn fun h => (s.order h).val)[i.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),
      Option.getD_some, List.getElem_ofFn]
  have right : base.key.order[j.val]?.getD 0 = (s.order j).val := by
    change (List.ofFn fun h => (s.order h).val)[j.val]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt),
      Option.getD_some, List.getElem_ofFn]
  have order : (GridKey.exchange (base.key,i.val,j.val)).order =
      List.ofFn (fun k => ((s.exchange i j).order k).val) := by
    apply List.ext_getElem
    · simp only [GridKey.exchange, List.length_map, List.length_zipIdx, GridCell.key, List.length_ofFn]
      rfl
    · intro k inputValid outputValid
      let t : Fin n := ⟨k,by simpa only [List.length_ofFn] using outputValid⟩
      simp only [GridKey.exchange, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        left, right]
      simp only [GridCell.key, List.getElem_ofFn]
      change (if t.val == i.val then (s.order j).val else
        if t.val == j.val then (s.order i).val else (s.order t).val) =
        (s.order (Equiv.swap i j t)).val
      by_cases first : t = i
      · simp only [first, beq_self_eq_true, ↓reduceIte, Equiv.swap_apply_left]
      · have firstFalse : (t.val == i.val) = false := beq_eq_false_iff_ne.mpr (fun h => first (Fin.ext h))
        simp only [firstFalse, Bool.false_eq_true, ↓reduceIte]
        by_cases second : t = j
        · simp only [second, beq_self_eq_true, ↓reduceIte, Equiv.swap_apply_right]
        · have secondFalse : (t.val == j.val) = false := beq_eq_false_iff_ne.mpr (fun h => second (Fin.ext h))
          simp only [secondFalse, Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne first second]
  exact congrArg₂ GridKey.mk rfl order

def GridKey.cross (input : GridKey × Nat) : GridKey × Nat :=
  let (key,omitted) := input
  let dimension := key.origin.length
  if omitted == 0 then (key.forward, dimension)
  else if omitted == dimension then (key.backward,0)
  else (GridKey.exchange (key,omitted-1,omitted), omitted)

ptime_compile GridKey.lift
ptime_compile GridKey.restrictLower
ptime_compile GridKey.forward
ptime_compile GridKey.backward
ptime_compile GridKey.exchange
ptime_compile GridKey.cross

end TFNP.Kuhn
