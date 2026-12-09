module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDomain
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Coordinates from adjacent differences

Take adjacent differences of the ordered coordinates to obtain the
nonnegative simplex coordinates. Their sum is the final ordered
coordinate. Two vertices of the same Kuhn simplex differ by at most
one in each of these coordinates.
-/

namespace TFNP.Kuhn

open scoped BigOperators

@[expose] public section

def prefixCoordinate {n : Nat} (point : Fin n → Int) : Nat → Int
  | 0 => 0
  | i+1 => if h : i < n then point ⟨i,h⟩ else 0

def weight {n : Nat} (point : Fin n → Int) (i : Fin n) : Int :=
  prefixCoordinate point (i.val+1) - prefixCoordinate point i.val

@[simp] theorem prefixCoordinate_zero {n : Nat} (point : Fin n → Int) :
    prefixCoordinate point 0 = 0 := rfl

theorem prefixCoordinate_succ {n : Nat} (point : Fin n → Int) {i : Nat} (hi : i < n) :
    prefixCoordinate point (i+1) = point ⟨i,hi⟩ := by
  simp only [prefixCoordinate, hi, ↓reduceDIte]

theorem weight_nonnegative {n : Nat} {side : Int} (point : Fin n → Int) (valid : InOrderedSimplex side point)
    (i : Fin n) : 0 ≤ weight point i := by
  unfold weight
  rw [prefixCoordinate_succ _ i.isLt]
  rcases i with ⟨j,hj⟩
  cases j with
  | zero =>
    rw [prefixCoordinate_zero, sub_zero]
    exact valid.lower _
  | succ j =>
    have below : j < n := by omega
    rw [prefixCoordinate_succ _ below]
    exact sub_nonneg.mpr (valid.sorted (by change j ≤ j+1; omega))

theorem weight_sum {n : Nat} (point : Fin n → Int) :
    (∑ i, weight point i) = prefixCoordinate point n := by
  change (∑ i : Fin n, (prefixCoordinate point (i.val+1) - prefixCoordinate point i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => prefixCoordinate point (i+1) - prefixCoordinate point i),
    Finset.sum_range_sub, prefixCoordinate_zero, sub_zero]

theorem weight_sum_le_side {n : Nat} {side : Int} (point : Fin n → Int) (sideNonnegative : 0 ≤ side)
    (valid : InOrderedSimplex side point) : (∑ i, weight point i) ≤ side := by
  rw [weight_sum]
  cases n with
  | zero => exact sideNonnegative
  | succ n =>
    rw [prefixCoordinate_succ _ (Nat.lt_succ_self n)]
    exact valid.upper _

private theorem vertex_prefix_difference {n : Nat} (s : Simplex n) (a b : Fin (n+1)) (ordered : a ≤ b)
    (k : Nat) (within : k ≤ n) :
    let delta := prefixCoordinate (s.vertex b) k - prefixCoordinate (s.vertex a) k
    0 ≤ delta ∧ delta ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have inside : k < n := by omega
    simp only [prefixCoordinate_succ _ inside]
    have h := s.vertex_mono (⟨k,inside⟩ : Fin n) ordered
    have aLo := (s.vertex_bounds a ⟨k,inside⟩).1
    have bHi := (s.vertex_bounds b ⟨k,inside⟩).2
    change 0 ≤ s.vertex b ⟨k,inside⟩ - s.vertex a ⟨k,inside⟩ ∧
      s.vertex b ⟨k,inside⟩ - s.vertex a ⟨k,inside⟩ ≤ 1
    constructor
    · exact sub_nonneg.mpr h
    · omega

theorem Simplex.weight_distance {n : Nat} (s : Simplex n) (a b : Fin (n+1)) (i : Fin n) :
    |weight (s.vertex a) i - weight (s.vertex b) i| ≤ 1 := by
  have ordered (a b : Fin (n+1)) (h : a ≤ b) :
      |weight (s.vertex a) i - weight (s.vertex b) i| ≤ 1 := by
    obtain ⟨lower, upper⟩ := vertex_prefix_difference s a b h i.val i.isLt.le
    obtain ⟨lowerNext, upperNext⟩ := vertex_prefix_difference s a b h (i.val+1) i.isLt
    rw [abs_le]
    unfold weight
    constructor <;> omega
  rcases le_total a b with le | le
  · exact ordered a b le
  · rw [abs_sub_comm]
    exact ordered b a le

end

end TFNP.Kuhn
