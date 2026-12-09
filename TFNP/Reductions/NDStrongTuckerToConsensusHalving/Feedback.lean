import Mathlib.Tactic

/-! # Feedback agents force both signs among the reliable circuit copies -/

namespace TFNP.NDStrongTucker

private theorem sum_bounds (samples : List Rat) (unit : ∀ s ∈ samples, -1 ≤ s ∧ s ≤ 1) :
    -(samples.length : Rat) ≤ samples.sum ∧ samples.sum ≤ samples.length := by
  induction samples with
  | nil => simp
  | cons s rest ih =>
    have first := unit s List.mem_cons_self
    have restBounds := ih (fun x hx => unit x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [first.1, first.2, restBounds.1, restBounds.2]

theorem feedback_covers_signs {epsilon : Rat} {dimensions : Nat} (positive : 0 < dimensions) (small : epsilon < 1 / 5)
    (reliable unreliable : List Rat) (count : reliable.length + unreliable.length = 3 * dimensions)
    (bad : unreliable.length ≤ dimensions) (pure : ∀ s ∈ reliable, s = 1 ∨ s = -1)
    (unit : ∀ s ∈ unreliable, -1 ≤ s ∧ s ≤ 1)
    (balance : |reliable.sum + unreliable.sum| ≤ (3 * (dimensions : Rat)) * epsilon) :
    (1 : Rat) ∈ reliable ∧ (-1 : Rat) ∈ reliable := by
  have dim : (0 : Rat) < dimensions := by exact_mod_cast positive
  have countRat : (reliable.length : Rat) + unreliable.length = 3 * dimensions := by exact_mod_cast count
  have badRat : (unreliable.length : Rat) ≤ dimensions := by exact_mod_cast bad
  have threshold : (3 * (dimensions : Rat)) * epsilon < dimensions := by
    have scaled := mul_lt_mul_of_pos_left small (show 0 < 3 * (dimensions : Rat) by positivity)
    linarith
  have unreliableBounds := sum_bounds unreliable unit
  obtain ⟨lower, upper⟩ := abs_le.mp balance
  have constant (sign : Rat) (samples : List Rat) (all : ∀ s ∈ samples, s = sign) :
      samples.sum = (samples.length : Rat) * sign := by
    induction samples with
    | nil => simp
    | cons s rest ih =>
      simp only [List.sum_cons, all s List.mem_cons_self, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih (fun x hx => all x (List.mem_cons_of_mem _ hx))]
      ring
  constructor
  · by_contra missing
    have all : ∀ s ∈ reliable, s = -1 := fun s member =>
      (pure s member).resolve_left (fun eq => missing (eq ▸ member))
    rw [constant (-1) reliable all] at lower
    nlinarith [unreliableBounds.2]
  · by_contra missing
    have all : ∀ s ∈ reliable, s = 1 := fun s member =>
      (pure s member).resolve_right (fun eq => missing (eq ▸ member))
    rw [constant 1 reliable all] at upper
    nlinarith [unreliableBounds.1]

end TFNP.NDStrongTucker
