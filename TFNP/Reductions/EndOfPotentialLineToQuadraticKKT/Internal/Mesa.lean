import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The affine pieces of a mesa

A mesa is the minimum of five affine pieces. The center has the
sampled gradient. The four sides have an additional slope that lowers
the mesa away from its center. Each piece has its own intercept to
account for perturbations in the circuit.

## Reference

Fearnley, Goldberg, Hollender and Savani, §4.1 and Lemma 4.2 of
[The Complexity of Computing KKT Solutions of Quadratic Programs](https://arxiv.org/html/2311.13738v2#S4).
-/

namespace TFNP.QuadraticKKT.Mesa

open scoped BigOperators

abbrev Point := Fin 2 → Rat

def dot (u v : Point) : Rat := ∑ i, u i*v i

def distanceLE (x y : Point) (r : Rat) : Prop :=
  ∀ axis, |x axis-y axis| ≤ r

inductive Face where
  | center
  | side (axis : Fin 2) (positive : Bool)
  deriving DecidableEq, Fintype

def oriented (positive : Bool) (z : Rat) : Rat :=
  if positive then z else -z

theorem oriented_abs (positive : Bool) (z : Rat) : |oriented positive z| = |z| := by
  cases positive <;> simp [oriented]

theorem oriented_sub (positive : Bool) (x y : Rat) :
    oriented positive (x-y) = oriented positive x-oriented positive y := by
  cases positive <;> simp [oriented]; ring

theorem oriented_flip (positive : Bool) (z : Rat) :
    oriented (!positive) z = -(oriented positive z) := by
  cases positive <;> simp [oriented]

structure Sample where
  location : Point
  gradient : Point
  intercept : Face → Rat

def Sample.plane (s : Sample) (x : Point) (face : Face) : Rat :=
  dot s.gradient (fun i => x i-s.location i) + s.intercept face

def Sample.piece (s : Sample) (mesh steepness : Rat) (x : Point) : Face → Rat
  | .center => s.plane x .center
  | .side axis positive => s.plane x (.side axis positive) +
      steepness*(mesh/2-oriented positive (x axis-s.location axis))

def Sample.value (s : Sample) (mesh steepness : Rat) (x : Point) : Rat :=
  Finset.univ.inf' ⟨.center,Finset.mem_univ _⟩ (s.piece mesh steepness x)

theorem Sample.value_le_piece (s : Sample) (mesh steepness : Rat) (x : Point) (face : Face) :
    s.value mesh steepness x ≤ s.piece mesh steepness x face :=
  Finset.inf'_le _ (Finset.mem_univ face)

theorem Sample.le_value (s : Sample) (mesh steepness : Rat) (x : Point) (lower : Rat)
    (bounds : ∀ face, lower ≤ s.piece mesh steepness x face) :
    lower ≤ s.value mesh steepness x := Finset.le_inf' _ _ (fun _ _ => bounds _)

theorem Sample.lt_value (s : Sample) (mesh steepness : Rat) (x : Point) (lower : Rat)
    (bounds : ∀ face, lower < s.piece mesh steepness x face) :
    lower < s.value mesh steepness x := by
  exact (Finset.lt_inf'_iff _).mpr (fun _ _ => bounds _)

theorem dot_abs_le (u v : Point) (x y : Rat)
    (uBound : ∀ i, |u i| ≤ x) (vBound : ∀ i, |v i| ≤ y) :
    |dot u v| ≤ 2*x*y := by
  have xNonneg := (abs_nonneg _).trans (uBound 0)
  have pointwise (i : Fin 2) : |u i*v i| ≤ x*y := by
    rw [abs_mul]
    exact mul_le_mul (uBound i) (vBound i) (abs_nonneg _) xNonneg
  rw [dot,Fin.sum_univ_two]
  have triangle := abs_add_le (u 0*v 0) (u 1*v 1)
  linarith only [triangle,pointwise 0,pointwise 1]

/-- A center covering the point with its mesh square supplies a
positive lower bound, independently of the intercept perturbations. -/
theorem Sample.value_ge_of_close (s : Sample) (mesh steepness : Rat) (x : Point)
    (steepnessNonneg : 0 ≤ steepness) (close : distanceLE x s.location (mesh/2))
    (gradient : ∀ i, |s.gradient i| ≤ 1/100) (intercept : ∀ face, 2/5 ≤ s.intercept face)
    (meshSmall : mesh ≤ 1) :
    1/3 ≤ s.value mesh steepness x := by
  have lo := (abs_le.mp (dot_abs_le s.gradient (fun i => x i-s.location i) (1/100) (mesh/2)
    gradient close)).1
  apply s.le_value
  intro face
  cases face with
  | center =>
    change (1/3 : Rat) ≤ dot s.gradient (fun i => x i-s.location i) + s.intercept .center
    linarith only [lo,intercept .center,meshSmall]
  | side axis positive =>
    have delta : oriented positive (x axis-s.location axis) ≤ mesh/2 :=
      (le_abs_self _).trans ((oriented_abs positive _).trans_le (close axis))
    have nonneg := mul_nonneg steepnessNonneg (sub_nonneg.mpr delta)
    change (1/3 : Rat) ≤ dot s.gradient (fun i => x i-s.location i) + s.intercept (.side axis positive) +
      steepness*(mesh/2-oriented positive (x axis-s.location axis))
    linarith only [lo,intercept (.side axis positive),meshSmall,nonneg]

/-- The mesa is nonpositive once a signed coordinate displacement is
far enough beyond its center square. -/
theorem Sample.value_le_zero_of_far (s : Sample) (mesh steepness : Rat) (x : Point)
    (steepnessPos : 0 < steepness) (box : distanceLE x s.location 1)
    (gradient : ∀ i, |s.gradient i| ≤ 1) (intercept : ∀ face, s.intercept face ≤ 1)
    (axis : Fin 2) (positive : Bool)
    (far : mesh/2+3/steepness ≤ oriented positive (x axis-s.location axis)) :
    s.value mesh steepness x ≤ 0 := by
  have dotUpper := (abs_le.mp (dot_abs_le s.gradient (fun i => x i-s.location i) 1 1
    gradient box)).2
  have wall := mul_le_mul_of_nonneg_left far steepnessPos.le
  have cancel : steepness*(3/steepness) = 3 := by field_simp
  rw [mul_add,cancel] at wall
  refine (s.value_le_piece mesh steepness x (.side axis positive)).trans ?_
  change dot s.gradient (fun i => x i-s.location i) + s.intercept (.side axis positive) +
    steepness*(mesh/2-oriented positive (x axis-s.location axis)) ≤ 0
  rw [mul_sub]
  linarith only [dotUpper,intercept (.side axis positive),wall]

end TFNP.QuadraticKKT.Mesa
