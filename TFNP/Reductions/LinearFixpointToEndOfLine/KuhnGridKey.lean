module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDirectedGrid
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# List coordinates for grid vertices

A grid key records its corner and the order of coordinate increments.
Its dimension is the corner length. Decoding checks the order and the
chamber condition. Invalid keys stay fixed under both directed maps.
-/

namespace TFNP.Kuhn

@[expose] public section

structure GridKey where
  origin : List Nat
  order : List Nat
  deriving DecidableEq, Repr

def GridCell.key {height : Nat} {side : Int} (cell : GridCell height side) : GridKey :=
  ⟨List.ofFn fun j => (cell.simplex.origin j).toNat, List.ofFn fun j => (cell.simplex.order j).val⟩

def orderOfList {n : Nat} (order : List Nat) (permutation : order.Perm (List.range n)) :
    Equiv.Perm (Fin n) :=
  {
    toFun := fun i =>
      let within : i.val < order.length := by
        rw [permutation.length_eq, List.length_range]
        exact i.isLt
      ⟨order[i.val], List.mem_range.mp (permutation.mem_iff.mp (List.getElem_mem within))⟩
    invFun := fun i => ⟨order.idxOf i.val, by
      have present : i.val ∈ order := permutation.mem_iff.mpr (List.mem_range.mpr i.isLt)
      simpa only [permutation.length_eq, List.length_range] using List.idxOf_lt_length_of_mem present⟩
    left_inv := by
      intro i
      apply Fin.ext
      have inside : i.val < order.length := by simpa only [permutation.length_eq, List.length_range] using i.isLt
      exact ((permutation.nodup_iff).mpr List.nodup_range).idxOf_getElem i.val inside
    right_inv := by
      intro i
      apply Fin.ext
      exact List.getElem_idxOf _
  }

def GridKey.simplex (key : GridKey) (orderOK : key.order.Perm (List.range key.origin.length)) :
    Simplex key.origin.length :=
  ⟨fun i => (key.origin[i.val] : Int), orderOfList key.order orderOK⟩

def GridKey.decode (height : Nat) (side : Int) (key : GridKey) : Option (GridCell height side) :=
  if within : key.origin.length ≤ height then
    if orderOK : key.order.Perm (List.range key.origin.length) then
      let s := key.simplex orderOK
      if chamber : s.InChamber side then some ⟨key.origin.length,within,s,chamber⟩ else none
    else none
  else none

theorem GridCell.key_injective {height : Nat} {side : Int} :
    Function.Injective (@GridCell.key height side) := by
  rintro ⟨d,bound,⟨a,p⟩,domain⟩ ⟨e,otherBound,⟨b,q⟩,otherDomain⟩ same
  have widths := congrArg (fun key => key.origin.length) same
  simp only [key,List.length_ofFn] at widths
  subst e
  have origins : a = b := by
    funext i
    have lists := congrArg GridKey.origin same
    have values := congrArg (fun xs : List Nat => xs[i.val]?.getD 0) lists
    change ((List.ofFn fun j => (a j).toNat)[i.val]?.getD 0) =
      ((List.ofFn fun j => (b j).toNat)[i.val]?.getD 0) at values
    have hiA : i.val < (List.ofFn fun j => (a j).toNat).length := by simp
    have hiB : i.val < (List.ofFn fun j => (b j).toNat).length := by simp
    simp only [List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB, Option.getD_some,
      List.getElem_ofFn] at values
    change (a i).toNat = (b i).toNat at values
    have aLower := domain.lower i
    have bLower := otherDomain.lower i
    change 0 ≤ a i at aLower
    change 0 ≤ b i at bLower
    omega
  have orders : p = q := by
    apply Equiv.ext
    intro i
    have lists := congrArg GridKey.order same
    have values := congrArg (fun xs : List Nat => xs[i.val]?.getD 0) lists
    change ((List.ofFn fun j => (p j).val)[i.val]?.getD 0) =
      ((List.ofFn fun j => (q j).val)[i.val]?.getD 0) at values
    have hiP : i.val < (List.ofFn fun j => (p j).val).length := by simp
    have hiQ : i.val < (List.ofFn fun j => (q j).val).length := by simp
    simp only [List.getElem?_eq_getElem hiP, List.getElem?_eq_getElem hiQ, Option.getD_some,
      List.getElem_ofFn] at values
    exact Fin.ext values
  cases origins
  cases orders
  rfl

theorem GridKey.key_of_decode {height : Nat} {side : Int} (key : GridKey) (cell : GridCell height side)
    (decoded : key.decode height side = some cell) : cell.key = key := by
  unfold decode at decoded
  split at decoded
  · split at decoded
    · dsimp only at decoded
      split at decoded
      · obtain rfl := (Option.some.inj decoded).symm
        cases key with
        | mk origin order =>
          simp only [GridCell.key, simplex, Int.toNat_natCast, List.ofFn_getElem]
          apply congrArg (GridKey.mk origin)
          apply List.ext_getElem
          · rw [List.length_ofFn]
            have h := List.Perm.length_eq ‹List.Perm _ _›
            simpa only [List.length_range] using h.symm
          · intro i hi hj
            simp only [List.getElem_ofFn, orderOfList]
            rfl
      · cases decoded
    · cases decoded
  · cases decoded

theorem GridCell.key_order_perm {height : Nat} {side : Int} (cell : GridCell height side) :
    cell.key.order.Perm (List.range cell.key.origin.length) := by
  simp only [key, List.length_ofFn]
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_range)).mpr
  · intro a
    rw [List.mem_ofFn, List.mem_range]
    refine ⟨fun ⟨j,h⟩ => h ▸ (cell.simplex.order j).isLt, fun h => ?_⟩
    refine ⟨cell.simplex.order.symm ⟨a,h⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
  · apply List.nodup_ofFn.mpr
    exact fun _ _ h => cell.simplex.order.injective (Fin.ext h)

theorem GridCell.decode_key {height : Nat} {side : Int} (cell : GridCell height side) :
    cell.key.decode height side = some cell := by
  have within : cell.key.origin.length ≤ height := by simpa only [key,List.length_ofFn] using cell.bound
  let k := cell.key
  let s := k.simplex cell.key_order_perm
  let dimensionEq : k.origin.length = cell.dimension := List.length_ofFn
  let index : Fin k.origin.length ≃ Fin cell.dimension := finCongr dimensionEq
  have points (i : Fin k.origin.length) : s.origin i = cell.simplex.origin (index i) := by
    change ((List.ofFn fun j => (cell.simplex.origin j).toNat)[i.val] : Int) = _
    rw [List.getElem_ofFn]
    exact Int.toNat_of_nonneg (cell.domain.lower (index i))
  have steps (i : Fin k.origin.length) : index (s.order i) = cell.simplex.order (index i) := by
    apply Fin.ext
    change (List.ofFn fun j => (cell.simplex.order j).val)[i.val]'(by have hi : i.val < cell.dimension := (index i).isLt; simpa only [List.length_ofFn] using hi) = _
    rw [List.getElem_ofFn]
    rfl
  have inverse (i : Fin k.origin.length) : index (s.order.symm i) = cell.simplex.order.symm (index i) := by
    apply cell.simplex.order.injective
    rw [← steps, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have chamber : s.InChamber side := by
    refine ⟨fun i => points i ▸ cell.domain.lower (index i), fun i => points i ▸ cell.domain.upper (index i), ?_, ?_⟩
    · intro i j ordered
      rw [points, points]
      exact cell.domain.sorted ordered
    · intro i j ordered tied
      rw [points, points] at tied
      have before := cell.domain.tiedOrder (i := index i) (j := index j) ordered tied
      rw [← inverse i, ← inverse j] at before
      exact before
  have decoded : k.decode height side = some ⟨k.origin.length,within,s,chamber⟩ := by
    rw [GridKey.decode, dite_eq_left within, dite_eq_left cell.key_order_perm, dite_eq_left chamber]
  have same := k.key_of_decode _ decoded
  exact decoded.trans (congrArg some (GridCell.key_injective same))

def GridKey.step {height : Nat} {side : Int} (family : ColorFamily height side) (sidePositive : 0 < side)
    (key : GridKey) (outgoing : Bool) : GridKey :=
  match key.decode height side with
  | none => key
  | some cell => (cell.step family sidePositive outgoing).key

@[simp] theorem GridCell.key_step {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool) :
    cell.key.step family sidePositive outgoing = (cell.step family sidePositive outgoing).key := by
  rw [GridKey.step, cell.decode_key]

theorem GridKey.step_invalid {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (key : GridKey) (outgoing : Bool)
    (invalid : key.decode height side = none) : key.step family sidePositive outgoing = key := by
  rw [step, invalid]

theorem GridKey.break_cell {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (key : GridKey) (outgoing : Bool)
    (other : key ≠ (GridCell.start height side).key)
    (broken : (key.step family sidePositive outgoing).step family sidePositive (!outgoing) ≠ key) :
    ∃ cell, key.decode height side = some cell ∧ cell ≠ GridCell.start height side ∧
      (cell.step family sidePositive outgoing).step family sidePositive (!outgoing) ≠ cell := by
  cases decoded : key.decode height side with
  | none =>
    exact False.elim (broken (by rw [key.step_invalid family sidePositive outgoing decoded,
      key.step_invalid family sidePositive (!outgoing) decoded]))
  | some cell =>
    have sameKey := key.key_of_decode cell decoded
    have notStart : cell ≠ GridCell.start height side := fun same => other (sameKey.symm.trans (congrArg GridCell.key same))
    refine ⟨cell,rfl,notStart, ?_⟩
    intro same
    apply broken
    rw [← sameKey, GridCell.key_step, GridCell.key_step, same]

theorem GridKey.start_step {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (dimension : 0 < height) :
    (GridCell.start height side).key.step family sidePositive false = (GridCell.start height side).key ∧
      (GridCell.start height side).key.step family sidePositive true ≠ (GridCell.start height side).key := by
  obtain ⟨pred, succ⟩ := GridCell.start_step family sidePositive dimension
  rw [GridCell.key_step, GridCell.key_step, pred]
  exact ⟨rfl, fun same => succ (GridCell.key_injective same)⟩

end

end TFNP.Kuhn
