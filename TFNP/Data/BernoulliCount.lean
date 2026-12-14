import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite expectations for independent Bernoulli variables

The expectation of a function of the number of successes is evaluated by
conditioning on the first trial. The trials may have different success
probabilities. All identities and bounds use rational arithmetic.
-/

namespace TFNP.BernoulliCount

def expect : List Rat → (Nat → Rat) → Rat
  | [], f => f 0
  | p :: ps, f => (1 - p) * expect ps f + p * expect ps (fun k => f (k + 1))

def variance (ps : List Rat) : Rat :=
  (ps.map (fun p => p * (1 - p))).sum

theorem expect_congr (ps : List Rat) {f g : Nat → Rat} (eq : ∀ k ≤ ps.length, f k = g k) :
    expect ps f = expect ps g := by
  induction ps generalizing f g with
  | nil => exact eq 0 (by simp)
  | cons p ps ih =>
    rw [expect, expect, ih (fun k hk => eq k (by simp only [List.length_cons]; omega)),
      ih (fun k hk => eq (k + 1) (by simp only [List.length_cons]; omega))]

theorem expect_mono (ps : List Rat) {f g : Nat → Rat}
    (unit : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (ordered : ∀ k ≤ ps.length, f k ≤ g k) :
    expect ps f ≤ expect ps g := by
  induction ps generalizing f g with
  | nil => exact ordered 0 (by simp)
  | cons p ps ih =>
    have head := unit p List.mem_cons_self
    have tail q (hq : q ∈ ps) := unit q (List.mem_cons_of_mem p hq)
    rw [expect, expect]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (ih tail (fun k hk => ordered k (by simp only [List.length_cons]; omega))) (sub_nonneg.mpr head.2))
      (mul_le_mul_of_nonneg_left
        (ih tail (fun k hk => ordered (k + 1) (by simp only [List.length_cons]; omega))) head.1)

@[simp] theorem expect_const (ps : List Rat) (c : Rat) : expect ps (fun _ => c) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [expect, ih]
    ring

theorem expect_add (ps : List Rat) (f g : Nat → Rat) :
    expect ps (fun k => f k + g k) = expect ps f + expect ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [expect, ih]
    ring

theorem expect_mul_const (ps : List Rat) (a : Rat) (f : Nat → Rat) :
    expect ps (fun k => a * f k) = a * expect ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [expect, ih]
    ring

theorem expect_id (ps : List Rat) : expect ps (fun k => (k : Rat)) = ps.sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have shift : expect ps (fun k => ((k + 1 : Nat) : Rat)) = ps.sum + 1 := by
      simp only [Nat.cast_add, Nat.cast_one, expect_add, expect_const, ih]
    rw [expect, ih, shift, List.sum_cons]
    ring

theorem expect_square (ps : List Rat) :
    expect ps (fun k => (k : Rat)^2) = ps.sum^2 + variance ps := by
  induction ps with
  | nil => simp [expect, variance]
  | cons p ps ih =>
    have shift : expect ps (fun k => ((k + 1 : Nat) : Rat)^2) =
        (ps.sum^2 + variance ps) + 2 * ps.sum + 1 := by
      calc
        _ = expect ps (fun k => ((k : Rat)^2 + 2 * (k : Rat)) + 1) := by
          apply expect_congr
          intro k _
          push_cast
          ring
        _ = _ := by rw [expect_add, expect_add, expect_mul_const, expect_const, expect_id, ih]
    rw [expect, ih, shift, List.sum_cons]
    change (1 - p) * (ps.sum^2 + variance ps) +
      p * (ps.sum^2 + variance ps + 2 * ps.sum + 1) =
        (p + ps.sum)^2 + (p * (1 - p) + variance ps)
    ring

theorem expect_centered_square (ps : List Rat) :
    expect ps (fun k => ((k : Rat) - ps.sum)^2) = variance ps := by
  calc
    _ = expect ps (fun k => ((k : Rat)^2 + (-2 * ps.sum) * (k : Rat)) + ps.sum^2) := by
      apply expect_congr
      intro k _
      ring
    _ = _ := by
      rw [expect_add, expect_add, expect_mul_const, expect_const, expect_id, expect_square]
      ring

theorem variance_le (ps : List Rat) : variance ps ≤ ps.length / (4 : Rat) := by
  induction ps with
  | nil => simp [variance]
  | cons p ps ih =>
    simp only [variance, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
    nlinarith [sq_nonneg (p - 1 / 2)]

/-- A Chebyshev bound for any event that is separated from the mean. -/
theorem expect_event_le (ps : List Rat) (event : Nat → Bool) (unit : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    {distance : Rat} (positive : 0 < distance)
    (tail : ∀ k ≤ ps.length, event k = true → distance ≤ |(k : Rat) - ps.sum|) :
    expect ps (fun k => if event k then 1 else 0) ≤ (ps.length : Rat) / (4 * distance^2) := by
  have square : 0 < distance^2 := pow_pos positive _
  have bound : distance^2 * expect ps (fun k => if event k then 1 else 0) ≤ variance ps := by
    rw [← expect_mul_const, ← expect_centered_square]
    apply expect_mono ps unit
    intro k hk
    cases holds : event k with
    | false => simp [sq_nonneg]
    | true =>
      simp only [ite_true, mul_one]
      have power := pow_le_pow_left₀ positive.le (tail k hk holds) 2
      by_cases sign : 0 ≤ (k : Rat) - ps.sum
      · rwa [abs_of_nonneg sign] at power
      · rwa [abs_of_neg (lt_of_not_ge sign), neg_sq] at power
  have scaled := bound.trans (variance_le ps)
  apply (le_div_iff₀ (mul_pos (by norm_num) square)).mpr
  have four := mul_le_mul_of_nonneg_left scaled (show (0 : Rat) ≤ 4 by norm_num)
  linarith

end TFNP.BernoulliCount
