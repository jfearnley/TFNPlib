import TFNP.Problems.QuadraticKKT.Semantics

/-! # Changes in the quadratic objective along a coordinate -/

namespace TFNP.QuadraticKKT

open RationalCircuit (read)

private def linearObjective : List Rational → (Nat → Rat) → Rat
  | [], _ => 0
  | c :: cs, x => c.toRat * x 0 + linearObjective cs (fun j => x (j+1))

/-- The represented polynomial, with constant term zero. -/
def Instance.objective (g : Instance) (x : Nat → Rat) : Rat :=
  linearObjective g.linear x +
    (g.quadratic.map fun t => t.coefficient.toRat * x t.left * x t.right).sum

/-- The coefficient of `x_i²`, adding contributions from repeated terms. -/
def Instance.diagonal (g : Instance) (i : Nat) : Rat :=
  (g.quadratic.map fun t => if t.left = i ∧ t.right = i then t.coefficient.toRat else 0).sum

private theorem linearObjective_update (cs : List Rational) (x : Nat → Rat) (i : Nat) (s : Rat) :
    linearObjective cs (Function.update x i (x i + s)) =
      linearObjective cs x + s * (read cs i).toRat := by
  induction cs generalizing x i with
  | nil => simp [linearObjective, RationalCircuit.read]
  | cons c cs ih =>
    cases i with
    | zero =>
      have rest : (fun j => Function.update x 0 (x 0 + s) (j+1)) = fun j => x (j+1) := by
        funext j
        exact Function.update_of_ne (Nat.succ_ne_zero j) _ _
      simp only [linearObjective, Function.update_self, rest, RationalCircuit.read,
        List.getElem?_cons_zero, Option.getD_some]
      ring
    | succ i =>
      have rest : (fun j => Function.update x (i+1) (x (i+1) + s) (j+1)) =
          Function.update (fun j => x (j+1)) i (x (i+1) + s) := by
        funext j
        by_cases same : j = i
        · subst j
          simp
        · have other : j+1 ≠ i+1 := fun equal => same (Nat.succ.inj equal)
          rw [Function.update_of_ne other, Function.update_of_ne same]
      rw [linearObjective, rest, ih]
      simp only [Function.update_of_ne ((Nat.succ_ne_zero i).symm), linearObjective,
        RationalCircuit.read, List.getElem?_cons_succ]
      ring

private theorem monomial_update (t : Monomial) (x : Nat → Rat) (i : Nat) (s : Rat) :
    let y := Function.update x i (x i + s)
    t.coefficient.toRat * y t.left * y t.right =
      t.coefficient.toRat * x t.left * x t.right + s * t.slope x i +
        s^2 * (if t.left = i ∧ t.right = i then t.coefficient.toRat else 0) := by
  by_cases left : t.left = i <;> by_cases right : t.right = i <;>
    simp [Monomial.slope, left, right] <;> ring

private theorem quadraticObjective_update (ts : List Monomial) (x : Nat → Rat) (i : Nat) (s : Rat) :
    let y := Function.update x i (x i + s)
    (ts.map fun t => t.coefficient.toRat * y t.left * y t.right).sum =
      (ts.map fun t => t.coefficient.toRat * x t.left * x t.right).sum +
        s * (ts.map fun t => t.slope x i).sum +
        s^2 * (ts.map fun t => if t.left = i ∧ t.right = i then t.coefficient.toRat else 0).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [monomial_update, ih]
    ring

/-- On the coordinate line through `x`, the linear coefficient in the
step size is the gradient coordinate. This identity also holds at either
box boundary and for negative steps. -/
theorem Instance.objective_update (g : Instance) (x : Nat → Rat) (i : Nat) (s : Rat) :
    g.objective (Function.update x i (x i + s)) =
      g.objective x + s * g.gradient x i + s^2 * g.diagonal i := by
  unfold Instance.objective Instance.gradient Instance.diagonal
  rw [linearObjective_update, quadraticObjective_update]
  ring

theorem Instance.gradient_update_same (g : Instance) (x : Nat → Rat) (i : Nat) (s : Rat) :
    g.gradient (Function.update x i (x i + s)) i = g.gradient x i + 2 * s * g.diagonal i := by
  let y := Function.update x i (x i + s)
  have addOne : Function.update y i (y i + 1) = Function.update x i (x i + (s + 1)) := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [y, add_assoc]
    · simp [y, Function.update_of_ne eq]
  have first := g.objective_update x i s
  have second := g.objective_update y i 1
  have total := g.objective_update x i (s + 1)
  rw [addOne] at second
  change g.objective y = _ at first
  change g.gradient y i = _
  nlinarith only [first, second, total]

/-- At a grid point with no improving coordinate step, the two allowed
directions give the approximate first-order conditions. -/
theorem Instance.gradient_bounds_of_grid_localMin (g : Instance) (x : Nat → Rat) (i : Nat)
    {step curvature : Rat} (stepPos : 0 < step) (curvatureBound : g.diagonal i ≤ curvature)
    (down : 0 < x i → g.objective x ≤ g.objective (Function.update x i (x i + (-step))))
    (up : x i < 1 → g.objective x ≤ g.objective (Function.update x i (x i + step))) :
    (0 < x i → g.gradient x i ≤ step * curvature) ∧
      (x i < 1 → -(step * curvature) ≤ g.gradient x i) := by
  have cap := mul_le_mul_of_nonneg_left curvatureBound stepPos.le
  constructor
  · intro inside
    have h := down inside
    rw [g.objective_update] at h
    have sign : 0 ≤ step * (step * g.diagonal i - g.gradient x i) := by nlinarith only [h]
    have slope := (mul_nonneg_iff_of_pos_left stepPos).mp sign
    linarith
  · intro inside
    have h := up inside
    rw [g.objective_update] at h
    have sign : 0 ≤ step * (step * g.diagonal i + g.gradient x i) := by nlinarith only [h]
    have slope := (mul_nonneg_iff_of_pos_left stepPos).mp sign
    linarith

theorem clampedResidual_le {x dx tolerance : Rat} (lo : 0 ≤ x) (hi : x ≤ 1)
    (err : 0 ≤ tolerance)
    (below : 0 < x → dx ≤ tolerance) (above : x < 1 → -tolerance ≤ dx) :
    |max 0 (min 1 (x - dx)) - x| ≤ tolerance := by
  apply abs_le.mpr
  constructor
  · have lower : x - tolerance ≤ max 0 (min 1 (x - dx)) := by
      by_cases positive : 0 < x
      · exact (le_min (by linarith) (by linarith [below positive])).trans (le_max_right ..)
      · exact (show x-tolerance ≤ 0 by linarith).trans (le_max_left ..)
    linarith
  · have upper : max 0 (min 1 (x - dx)) ≤ x + tolerance := by
      apply max_le (by linarith)
      by_cases interior : x < 1
      · exact (min_le_right ..).trans (by linarith [above interior])
      · exact (min_le_left ..).trans (by linarith)
    linarith

end TFNP.QuadraticKKT
