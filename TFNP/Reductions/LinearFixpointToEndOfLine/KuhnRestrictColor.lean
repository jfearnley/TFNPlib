module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSperner
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnBoundary

/-!
# Restricting a Sperner coloring to the lower face

Prepending zero inserts a zero weight at the highest color and leaves
the other weights, including the simplex slack, unchanged. It gives a
compatible coloring in one fewer dimension.
-/

namespace TFNP.Kuhn

open scoped BigOperators

@[expose] public section

def prependZero {n : Nat} (point : Fin n → Int) : Fin (n+1) → Int := Fin.cases 0 point

@[simp] theorem prependZero_zero {n : Nat} (point : Fin n → Int) : prependZero point 0 = 0 := rfl

@[simp] theorem prependZero_succ {n : Nat} (point : Fin n → Int) (i : Fin n) :
    prependZero point i.succ = point i := rfl

theorem prependZero_inOrderedSimplex {n : Nat} {side : Int} {point : Fin n → Int}
    (sideNonnegative : 0 ≤ side) (inDomain : InOrderedSimplex side point) :
    InOrderedSimplex side (prependZero point) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Fin.cases (le_refl _) (fun j => inDomain.lower j) i
  · intro i
    exact Fin.cases sideNonnegative (fun j => inDomain.upper j) i
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j _
      exact Fin.cases (le_refl _) (fun b => inDomain.lower b) j
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        have bad := Fin.val_le_of_le h
        simp at bad
      · exact fun h => inDomain.sorted (Fin.succ_le_succ_iff.mp h)

@[simp] theorem weight_prependZero_zero {n : Nat} (point : Fin n → Int) :
    weight (prependZero point) 0 = 0 := by
  rw [weight_zero, prependZero_zero]

private theorem prefixCoordinate_prependZero {n : Nat} (point : Fin n → Int) (k : Nat) (h : k ≤ n) :
    prefixCoordinate (prependZero point) (k+1) = prefixCoordinate point k := by
  cases k with
  | zero =>
    rw [prefixCoordinate_zero, prefixCoordinate_succ _ (Nat.zero_lt_succ n)]
    rfl
  | succ k =>
    have hk : k < n := h
    rw [prefixCoordinate_succ _ (Nat.succ_lt_succ hk), prefixCoordinate_succ _ hk]
    rfl

@[simp] theorem weight_prependZero_succ {n : Nat} (point : Fin n → Int) (i : Fin n) :
    weight (prependZero point) i.succ = weight point i := by
  change prefixCoordinate (prependZero point) (i.val+1+1) -
    prefixCoordinate (prependZero point) (i.val+1) = _
  rw [prefixCoordinate_prependZero _ _ i.isLt, prefixCoordinate_prependZero _ _ i.isLt.le]
  rfl

theorem weight_sum_prependZero {n : Nat} (point : Fin n → Int) :
    (∑ i, weight (prependZero point) i) = ∑ i, weight point i := by
  simp only [Fin.sum_univ_succ, weight_prependZero_zero, weight_prependZero_succ, zero_add]

theorem Simplex.lift_vertex_prependZero {n : Nat} (s : Simplex n) (j : Fin (n+1)) :
    s.lift.vertex j.castSucc = prependZero (s.vertex j) := by
  funext i
  exact Fin.cases (s.lift_vertex_zero j) (s.lift_vertex_succ j) i

def restrictColor {n : Nat} (color : PointColor (n+1)) (point : Fin n → Int) : Fin (n+1) :=
  if h : color (prependZero point) = Fin.last (n+1) then 0
  else (color (prependZero point)).castPred h

private theorem first_highest {n : Nat} : (0 : Fin (n+1)).rev.succ = Fin.last (n+1) := by
  apply Fin.ext
  simp

private theorem later_color {n : Nat} (i : Fin n) :
    i.succ.rev.succ = (i.rev.succ).castSucc := by
  apply Fin.ext
  simp [Fin.val_rev]

theorem IsSperner.restrictColor_compatible {n : Nat} {side : Int} {color : PointColor (n+1)}
    (proper : IsSperner side color) (sideNonnegative : 0 ≤ side) {point : Fin n → Int}
    (inDomain : InOrderedSimplex side point) :
    color (prependZero point) = (restrictColor color point).castSucc := by
  have nz : color (prependZero point) ≠ Fin.last (n+1) := by
    intro high
    rw [← first_highest] at high
    have pos := proper.coordinate _ (prependZero_inOrderedSimplex sideNonnegative inDomain) 0 high
    rw [weight_prependZero_zero] at pos
    exact (lt_irrefl 0) pos
  rw [restrictColor, dite_eq_right nz, Fin.castSucc_castPred]

theorem IsSperner.restrictColor {n : Nat} {side : Int} {color : PointColor (n+1)}
    (proper : IsSperner side color) (sideNonnegative : 0 ≤ side) :
    IsSperner side (Kuhn.restrictColor color) := by
  constructor
  · intro point inDomain colored
    have padded := prependZero_inOrderedSimplex sideNonnegative inDomain
    have compatible := proper.restrictColor_compatible sideNonnegative inDomain
    have slack := proper.slack _ padded (by rw [compatible, colored]; rfl)
    rwa [weight_sum_prependZero] at slack
  · intro point inDomain i colored
    have padded := prependZero_inOrderedSimplex sideNonnegative inDomain
    have compatible := proper.restrictColor_compatible sideNonnegative inDomain
    have positive := proper.coordinate _ padded i.succ (by rw [compatible, colored, later_color])
    rwa [weight_prependZero_succ] at positive

end

end TFNP.Kuhn
