module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Int.Basic

/-!
# Facet moves in the Kuhn triangulation

A simplex in an integer grid cell is determined by its lower corner and
the order in which its coordinate steps are taken. Its interior facet
moves exchange consecutive steps. Crossing the first facet shifts the
corner and rotates the steps.

## References

Harold W. Kuhn, [Some Combinatorial Lemmas in Topology](https://doi.org/10.1147/rd.45.0518).
-/

namespace TFNP.Kuhn

@[expose] public section

structure Simplex (n : Nat) where
  origin : Fin n → Int
  order : Equiv.Perm (Fin n)

def Simplex.vertex {n : Nat} (simplex : Simplex n) (k : Fin (n+1)) (axis : Fin n) : Int :=
  simplex.origin axis + if (simplex.order.symm axis).val < k.val then 1 else 0

/-- The lattice vertices of a simplex are distinct. -/
theorem Simplex.vertex_injective {n : Nat} (simplex : Simplex n) :
    Function.Injective simplex.vertex := by
  intro a b equal
  apply Fin.ext
  by_contra distinct
  have distinguish (a b : Fin (n+1)) (less : a.val < b.val) : simplex.vertex a ≠ simplex.vertex b := by
    intro same
    let p : Fin n := ⟨a.val, by have bound := b.isLt; omega⟩
    have atAxis := congrFun same (simplex.order p)
    simp only [Simplex.vertex, Equiv.symm_apply_apply] at atAxis
    change simplex.origin (simplex.order p) + (if a.val < a.val then 1 else 0) =
      simplex.origin (simplex.order p) + (if a.val < b.val then 1 else 0) at atAxis
    simp [less] at atAxis
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact distinguish a b lt equal
  · exact distinguish b a gt equal.symm

/-- Exchange two consecutive coordinate steps without moving the corner. -/
def Simplex.exchange {n : Nat} (simplex : Simplex n) (i j : Fin n) : Simplex n :=
  ⟨simplex.origin, (Equiv.swap i j).trans simplex.order⟩

private theorem swap_below_cut {n : Nat} (i j t : Fin n) (cut : Nat)
    (next : j.val = i.val+1) (cutOther : cut ≠ j.val) :
    (Equiv.swap i j t).val < cut ↔ t.val < cut := by
  by_cases left : t = i
  · subst t
    rw [Equiv.swap_apply_left]
    omega
  · by_cases right : t = j
    · subst t
      rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne left right]

/-- Exchanging the consecutive steps keeps every vertex except the one
between those steps. The two simplexes meet in that facet. -/
theorem Simplex.exchange_vertex {n : Nat} (simplex : Simplex n) (i j : Fin n) (k : Fin (n+1))
    (next : j.val = i.val+1) (other : k.val ≠ j.val) :
    (simplex.exchange i j).vertex k = simplex.vertex k := by
  funext axis
  simp only [Simplex.exchange, Simplex.vertex, Equiv.symm_trans_apply, Equiv.symm_swap,
    swap_below_cut i j (simplex.order.symm axis) k.val next other]

theorem Simplex.exchange_changes_vertex {n : Nat} (simplex : Simplex n) (i j : Fin n)
    (next : j.val = i.val+1) :
    (simplex.exchange i j).vertex j.castSucc ≠ simplex.vertex j.castSucc := by
  intro eq
  have atAxis := congrFun eq (simplex.order i)
  simp only [Simplex.exchange, Simplex.vertex, Equiv.symm_trans_apply, Equiv.symm_swap,
    Equiv.symm_apply_apply, Equiv.swap_apply_left, Fin.val_castSucc] at atAxis
  have less : i.val < j.val := by omega
  simp [less] at atAxis

theorem Simplex.exchange_twice {n : Nat} (simplex : Simplex n) (i j : Fin n) :
    (simplex.exchange i j).exchange i j = simplex := by
  cases simplex with
  | mk origin order =>
    have orderEq : (Equiv.swap i j).trans ((Equiv.swap i j).trans order) = order := by
      ext x
      simp [Equiv.trans_apply]
    simp only [Simplex.exchange, orderEq]

/-- Moving through the facet opposite the first vertex rotates the
steps and takes the second vertex as the new lower corner. -/
def Simplex.forward {n : Nat} (simplex : Simplex (n+1)) : Simplex (n+1) :=
  ⟨simplex.vertex (Fin.succ 0), (finRotate (n+1)).trans simplex.order⟩

private theorem inverse_rotate_zero (n : Nat) :
    (finRotate (n+1)).symm 0 = Fin.last n := by
  apply (finRotate (n+1)).injective
  rw [Equiv.apply_symm_apply, finRotate_last]

private theorem inverse_rotate_succ {n : Nat} (i : Fin n) :
    (finRotate (n+1)).symm i.succ = i.castSucc := by
  apply (finRotate (n+1)).injective
  rw [Equiv.apply_symm_apply]
  exact (finRotate_of_lt i.isLt).symm

private theorem rotated_indicator {n : Nat} (t k : Fin (n+1)) :
    (if t.val < 1 then 1 else 0 : Int) +
      (if ((finRotate (n+1)).symm t).val < k.val then 1 else 0) =
      (if t.val < k.val+1 then 1 else 0) := by
  refine Fin.cases ?_ (fun i => ?_) t
  · rw [inverse_rotate_zero]
    have kl := k.isLt
    have cut : ¬ n < k.val := by omega
    simp only [Fin.val_zero, Fin.val_last, Nat.zero_lt_succ, cut, ↓reduceIte]
    exact Int.add_zero _
  · rw [inverse_rotate_succ]
    have cut : ¬ i.val + 1 < 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_lt_succ_iff, cut, ↓reduceIte]
    exact Int.zero_add _

/-- The forward neighbor's first vertices are the original simplex's
vertices with the first vertex omitted, in their original order. -/
theorem Simplex.forward_vertex {n : Nat} (simplex : Simplex (n+1)) (k : Fin (n+1)) :
    simplex.forward.vertex k.castSucc = simplex.vertex k.succ := by
  funext axis
  let t := simplex.order.symm axis
  let first : Int := if t.val < 1 then 1 else 0
  let moved : Int := if ((finRotate (n+1)).symm t).val < k.val then 1 else 0
  let original : Int := if t.val < k.val+1 then 1 else 0
  change simplex.origin axis + first + moved = simplex.origin axis + original
  exact (Int.add_assoc ..).trans
    (congrArg (fun step : Int => simplex.origin axis + step) (rotated_indicator t k))

/-- The sign of the coordinate order is the orientation relative to the
standard orientation of the cube. -/
def Simplex.orientation {n : Nat} (simplex : Simplex n) : ℤˣ :=
  Equiv.Perm.sign simplex.order

theorem Simplex.exchange_orientation {n : Nat} (simplex : Simplex n) (i j : Fin n) (different : i ≠ j) :
    (simplex.exchange i j).orientation = -simplex.orientation := by
  simp [Simplex.orientation, Simplex.exchange, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap different]

/-- Moving through the last facet shifts the corner in the last step's
negative direction and reverses the rotation. -/
def Simplex.backward {n : Nat} (simplex : Simplex (n+1)) : Simplex (n+1) :=
  ⟨fun axis => simplex.origin axis - (if (simplex.order.symm axis).val = n then 1 else 0),
    (finRotate (n+1)).symm.trans simplex.order⟩

private theorem simplex_eq {n : Nat} (s t : Simplex n)
    (origin : s.origin = t.origin) (order : s.order = t.order) : s = t := by
  cases s
  cases t
  cases origin
  cases order
  rfl

private theorem rotate_first_iff_last {n : Nat} (x : Fin (n+1)) :
    (finRotate (n+1) x).val < 1 ↔ x.val = n := by
  constructor
  · intro h
    have first : finRotate (n+1) x = 0 := Fin.ext (Nat.lt_one_iff.mp h)
    have last : x = Fin.last n := (finRotate (n+1)).injective (first.trans finRotate_last.symm)
    exact congrArg Fin.val last
  · intro h
    have last : x = Fin.last n := Fin.ext h
    rw [last, finRotate_last]
    exact Nat.zero_lt_succ _

private theorem inverse_rotate_last_iff_first {n : Nat} (x : Fin (n+1)) :
    ((finRotate (n+1)).symm x).val = n ↔ x.val < 1 := by
  constructor
  · intro h
    have last : (finRotate (n+1)).symm x = Fin.last n := Fin.ext h
    have first : x = 0 := ((finRotate (n+1)).symm.injective (last.trans (inverse_rotate_zero n).symm))
    rw [first]
    exact Nat.zero_lt_succ _
  · intro h
    have first : x = 0 := Fin.ext (Nat.lt_one_iff.mp h)
    rw [first, inverse_rotate_zero]
    rfl

theorem Simplex.forward_backward {n : Nat} (s : Simplex (n+1)) : s.backward.forward = s := by
  apply simplex_eq
  · funext axis
    let t := s.order.symm axis
    change s.origin axis - (if t.val = n then 1 else 0) +
      (if (finRotate (n+1) t).val < 1 then 1 else 0) = s.origin axis
    simp only [rotate_first_iff_last, sub_add_cancel]
  · ext x
    simp [Simplex.forward, Simplex.backward, Equiv.trans_apply]

theorem Simplex.backward_forward {n : Nat} (s : Simplex (n+1)) : s.forward.backward = s := by
  apply simplex_eq
  · funext axis
    let t := s.order.symm axis
    change s.origin axis + (if t.val < 1 then 1 else 0) -
      (if ((finRotate (n+1)).symm t).val = n then 1 else 0) = s.origin axis
    simp only [inverse_rotate_last_iff_first, add_sub_cancel_right]
  · ext x
    simp [Simplex.forward, Simplex.backward, Equiv.trans_apply]

/-- The backward neighbor's vertices after its first are exactly the
original simplex's vertices before its last. -/
theorem Simplex.backward_vertex {n : Nat} (s : Simplex (n+1)) (k : Fin (n+1)) :
    s.backward.vertex k.succ = s.vertex k.castSucc := by
  rw [← forward_vertex, forward_backward]

/-- Incidence of the ordered facet obtained by omitting vertex `k`. -/
def Simplex.facetIncidence {n : Nat} (simplex : Simplex n) (k : Fin (n+1)) : ℤˣ :=
  simplex.orientation * (-1)^k.val

theorem Simplex.exchange_facetIncidence {n : Nat} (s : Simplex n) (i j : Fin n) (different : i ≠ j) :
    (s.exchange i j).facetIncidence j.castSucc = -s.facetIncidence j.castSucc := by
  rw [facetIncidence, facetIncidence, exchange_orientation _ _ _ different, neg_mul]

theorem Simplex.forward_facetIncidence {n : Nat} (s : Simplex (n+1)) :
    s.forward.facetIncidence (Fin.last (n+1)) = -s.facetIncidence 0 := by
  simp only [facetIncidence, orientation, Simplex.forward, Equiv.Perm.sign_trans, sign_finRotate,
    Nat.add_sub_cancel, Fin.val_last, Fin.val_zero, pow_zero, mul_one]
  calc
    _ = Equiv.Perm.sign s.order * ((-1 : ℤˣ)^n * (-1)^n) * (-1) := by
      rw [pow_succ]
      ac_rfl
    _ = _ := by rw [← mul_pow]; simp

theorem Simplex.backward_facetIncidence {n : Nat} (s : Simplex (n+1)) :
    s.backward.facetIncidence 0 = -s.facetIncidence (Fin.last (n+1)) := by
  have opposite := forward_facetIncidence s.backward
  rw [forward_backward] at opposite
  rw [opposite, neg_neg]

end

end TFNP.Kuhn
