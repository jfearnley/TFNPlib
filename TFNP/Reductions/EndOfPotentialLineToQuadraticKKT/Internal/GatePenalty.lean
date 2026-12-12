import TFNP.Problems.QuadraticKKT.Semantics
import Mathlib.Algebra.Order.Field.Basic

/-!
# The quadratic penalty for a truncated affine gate

The gate output is a variable in the unit interval. Two auxiliary box
variables account for overflow above one and below zero. At any KKT
point these variables eliminate the overflow from the derivative passed
back to the gate's input.

## Reference

Fearnley, Goldberg, Hollender and Savani, §3.1 and Lemmas 3.3–3.4 of
[The Complexity of Computing KKT Solutions of Quadratic Programs](https://arxiv.org/html/2311.13738v2#S3).
-/

namespace TFNP.QuadraticKKT.Backpropagation

def clip (x : Rat) : Rat := max 0 (min 1 x)

theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_sub_le {a b : Rat} (order : a ≤ b) : clip b - clip a ≤ b - a := by
  by_cases below : b ≤ 0
  · have low (t : Rat) (h : t ≤ 0) : clip t = 0 :=
      max_eq_left ((min_le_right 1 t).trans h)
    rw [low b below, low a (order.trans below), sub_self]
    exact sub_nonneg.mpr order
  · have upper : clip b ≤ b := max_le (le_of_not_ge below) (min_le_right ..)
    by_cases high : 1 ≤ a
    · have top (t : Rat) (h : 1 ≤ t) : clip t = 1 := by
        unfold clip
        rw [min_eq_left h, max_eq_right zero_le_one]
      rw [top a high, top b (high.trans order), sub_self]
      exact sub_nonneg.mpr order
    · have lower : a ≤ clip a := (le_min (le_of_not_ge high) le_rfl).trans (le_max_right ..)
      linarith

/-- A secant slope of clipping lies between zero and one, including at a
breakpoint. Either direction of the perturbation gives the same bound. -/
theorem clip_secant (a s : Rat) :
    ∃ slope : Rat, 0 ≤ slope ∧ slope ≤ 1 ∧ clip (a+s) - clip a = s*slope := by
  by_cases zero : s = 0
  · exact ⟨0, le_rfl, zero_le_one, by simp [zero]⟩
  refine ⟨(clip (a+s) - clip a) / s, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne zero with neg | pos
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (clip_mono (by linarith))) neg.le
    · exact div_nonneg (sub_nonneg.mpr (clip_mono (by linarith))) pos.le
  · rcases lt_or_gt_of_ne zero with neg | pos
    · apply (div_le_iff_of_neg neg).mpr
      have h := clip_sub_le (a := a+s) (b := a) (by linarith)
      linarith
    · apply (div_le_iff₀ pos).mpr
      have h := clip_sub_le (a := a) (b := a+s) (by linarith)
      linarith
  · field_simp

/-- Expanded gate penalty with the cancelling cross terms removed. -/
def gatePenalty (k a y u v : Rat) : Rat :=
  (y-a)^2 + (k*u)^2 + (k*v)^2 + 2*k*u*(1-a) + 2*k*v*a

theorem gatePenalty_paper (k a y u v : Rat) :
    gatePenalty k a y u v =
      (y+k*u-k*v-a)^2 + 2*k^2*u*v + 2*k*u*(1-y) + 2*k*v*y := by
  unfold gatePenalty
  ring

theorem gatePenalty_output_step (k a y u v s : Rat) :
    gatePenalty k a (y+s) u v - gatePenalty k a y u v = s*(2*(y-a)) + s^2 := by
  unfold gatePenalty
  ring

theorem gatePenalty_input_step (k a y u v s : Rat) :
    gatePenalty k (a+s) y u v - gatePenalty k a y u v =
      s*(-2*(y+k*u-k*v-a)) + s^2 := by
  unfold gatePenalty
  ring

theorem gatePenalty_upper_step (k a y u v s : Rat) :
    gatePenalty k a y (u+s) v - gatePenalty k a y u v =
      s*(2*k*(1+k*u-a)) + (k*s)^2 := by
  unfold gatePenalty
  ring

theorem gatePenalty_lower_step (k a y u v s : Rat) :
    gatePenalty k a y u (v+s) - gatePenalty k a y u v =
      s*(2*k*(k*v+a)) + (k*s)^2 := by
  unfold gatePenalty
  ring

theorem coordinateKKT_pos_scale (x d k : Rat) (positive : 0 < k) :
    CoordinateKKT x (k*d) ↔ CoordinateKKT x d := by
  have nonpos : k*d ≤ 0 ↔ d ≤ 0 := by
    constructor
    · intro h
      by_contra! bad
      exact (mul_pos positive bad).not_ge h
    · exact fun h => mul_nonpos_of_nonneg_of_nonpos positive.le h
  simp only [CoordinateKKT, nonpos, mul_nonneg_iff_of_pos_left positive]

theorem coordinateKKT_affine (x k t : Rat) (positive : 0 < k)
    (lo : 0 ≤ x) (hi : x ≤ 1) :
    CoordinateKKT x (k*x-t) ↔ x = clip (t/k) := by
  have mulEq : k*x-t = k*(x-t/k) := by field_simp
  rw [mulEq, coordinateKKT_pos_scale _ _ _ positive, coordinateKKT_iff_clamp lo hi, eq_comm]
  change x = clip (x - (x - t/k)) ↔ x = clip (t/k)
  rw [show x - (x - t/k) = t/k by ring]

private theorem mul_clip_of_le (k t : Rat) (positive : 0 < k) (far : t ≤ k) :
    k * clip (t/k) = max 0 t := by
  have upper : t/k ≤ 1 := (div_le_iff₀ positive).mpr (by simpa using far)
  unfold clip
  rw [min_eq_right upper]
  by_cases below : t ≤ 0
  · rw [max_eq_left below, max_eq_left (div_nonpos_of_nonpos_of_nonneg below positive.le), mul_zero]
  · have tpos : 0 < t := lt_of_not_ge below
    rw [max_eq_right tpos.le, max_eq_right (div_pos tpos positive).le]
    field_simp

/-- The two slack variables remove precisely the part of the affine
input lying outside the unit interval. -/
theorem auxiliary_clipping (k a u v : Rat) (positive : 0 < k) (aLo : -k ≤ a) (aHi : a ≤ k)
    (uLo : 0 ≤ u) (uHi : u ≤ 1) (vLo : 0 ≤ v) (vHi : v ≤ 1)
    (upper : CoordinateKKT u (2*k*(1+k*u-a)))
    (lower : CoordinateKKT v (2*k*(k*v+a))) :
    k*u = max 0 (a-1) ∧ k*v = max 0 (-a) ∧ a - k*u + k*v = clip a := by
  have twoK : 0 < 2*k := by positivity
  have uEq : u = clip ((a-1)/k) := by
    apply (coordinateKKT_affine u k (a-1) positive uLo uHi).mp
    rw [show k*u-(a-1) = 1+k*u-a by ring]
    exact (coordinateKKT_pos_scale _ _ _ twoK).mp upper
  have vEq : v = clip ((-a)/k) := by
    apply (coordinateKKT_affine v k (-a) positive vLo vHi).mp
    rw [show k*v-(-a) = k*v+a by ring]
    exact (coordinateKKT_pos_scale _ _ _ twoK).mp lower
  have uScaled : k*u = max 0 (a-1) := by rw [uEq, mul_clip_of_le k (a-1) positive (by linarith)]
  have vScaled : k*v = max 0 (-a) := by rw [vEq, mul_clip_of_le k (-a) positive (by linarith)]
  refine ⟨uScaled, vScaled, ?_⟩
  rw [uScaled, vScaled]
  rcases le_or_gt a 0 with nonpos | pos
  · unfold clip
    rw [max_eq_left (by linarith : a-1 ≤ 0), max_eq_right (by linarith : 0 ≤ -a),
      min_eq_right (by linarith : a ≤ 1), max_eq_left nonpos]
    ring
  · rw [max_eq_left (by linarith : -a ≤ 0)]
    rcases le_or_gt a 1 with inside | above
    · unfold clip
      rw [max_eq_left (by linarith : a-1 ≤ 0), min_eq_right inside, max_eq_right pos.le]
      ring
    · unfold clip
      rw [max_eq_right (by linarith : 0 ≤ a-1), min_eq_left above.le, max_eq_right zero_le_one]
      ring

/-- At a KKT point of the full quadratic, the later penalties contribute
a shift to the affine input of the gate. -/
theorem output_clipping (weight a y continuation : Rat) (positive : 0 < weight)
    (lo : 0 ≤ y) (hi : y ≤ 1) (kkt : CoordinateKKT y (2*weight*(y-a)+continuation)) :
    y = clip (a-continuation/(2*weight)) := by
  have scale : 0 < 2*weight := by positivity
  have derivative : 2*weight*(y-a)+continuation = 2*weight*y-(2*weight*a-continuation) := by ring
  rw [derivative, coordinateKKT_affine y (2*weight) (2*weight*a-continuation) scale lo hi] at kkt
  have center : (2*weight*a-continuation)/(2*weight) = a-continuation/(2*weight) := by field_simp
  simpa only [center] using kkt

/-- The derivative sent back through a gate is the continuation derivative
multiplied by a secant slope of clipping. The next step in the circuit
proof is to realize these slopes by nearby perturbed gate evaluations. -/
theorem gate_backpropagation (k a y u v weight continuation : Rat)
    (kPos : 0 < k) (weightPos : 0 < weight) (aLo : -k ≤ a) (aHi : a ≤ k)
    (yLo : 0 ≤ y) (yHi : y ≤ 1) (uLo : 0 ≤ u) (uHi : u ≤ 1)
    (vLo : 0 ≤ v) (vHi : v ≤ 1)
    (upper : CoordinateKKT u (2*k*(1+k*u-a)))
    (lower : CoordinateKKT v (2*k*(k*v+a)))
    (output : CoordinateKKT y (2*weight*(y-a)+continuation)) :
    ∃ slope : Rat, 0 ≤ slope ∧ slope ≤ 1 ∧
      weight*(-2*(y+k*u-k*v-a)) = continuation*slope := by
  have aux := (auxiliary_clipping k a u v kPos aLo aHi uLo uHi vLo vHi upper lower).2.2
  have value := output_clipping weight a y continuation weightPos yLo yHi output
  let shift := -(continuation/(2*weight))
  obtain ⟨slope, lo, hi, secant⟩ := clip_secant a shift
  refine ⟨slope, lo, hi, ?_⟩
  have difference : y - clip a = shift*slope := by
    rw [value]
    simpa only [shift, sub_eq_add_neg] using secant
  have residual : y+k*u-k*v-a = y-clip a := by rw [← aux]; ring
  rw [residual, difference]
  unfold shift
  field_simp

end TFNP.QuadraticKKT.Backpropagation
