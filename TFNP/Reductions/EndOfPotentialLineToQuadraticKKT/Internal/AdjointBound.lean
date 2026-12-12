import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Adjoint

/-! # Growth bound for the backwards derivative of a clipped circuit -/

namespace TFNP.QuadraticKKT.Backpropagation

private theorem adjointStep_abs_le (g : AffineGate) (slope k bound : Rat) (i j : Nat)
    (slopeLo : 0 ≤ slope) (slopeHi : slope ≤ 1)
    (coeff : |g.leftWeight.toRat|+|g.rightWeight.toRat| ≤ k)
    (a : Nat → Rat) (target : |a i| ≤ bound) (here : |a j| ≤ bound) :
    |adjointStep g slope i a j| ≤ (1+k)*bound := by
  let left := if g.left = j then g.leftWeight.toRat else 0
  let right := if g.right = j then g.rightWeight.toRat else 0
  have leftBound : |left| ≤ |g.leftWeight.toRat| := by
    by_cases h : g.left = j <;> simp [left,h]
  have rightBound : |right| ≤ |g.rightWeight.toRat| := by
    by_cases h : g.right = j <;> simp [right,h]
  have total : |left+right| ≤ k := (abs_add_le ..).trans ((add_le_add leftBound rightBound).trans coeff)
  have nonneg : 0 ≤ bound := (abs_nonneg _).trans target
  have penalty : |a i*slope*(left+right)| ≤ bound*k := by
    rw [abs_mul, abs_mul, abs_of_nonneg slopeLo]
    exact mul_le_mul ((mul_le_mul target slopeHi slopeLo nonneg).trans_eq (mul_one _)) total
      (abs_nonneg _) nonneg
  change |a j + a i*slope*(left+right)| ≤ _
  rw [add_mul, one_mul, mul_comm k bound]
  exact (abs_add_le ..).trans (add_le_add here penalty)

/-- Backward propagation through one gate grows the maximum coefficient
by at most one plus the coefficient bound for that gate. -/
theorem adjointSlope_abs_le (stages : List SlopeStage) (i j : Nat) (k bound : Rat)
    (a : Nat → Rat) (inside : j < i)
    (inputBound : ∀ l < i+stages.length, |a l| ≤ bound)
    (stageBound : ∀ s ∈ stages,
      (0 ≤ s.slopes.mean ∧ s.slopes.mean ≤ 1) ∧
        |s.gate.leftWeight.toRat|+|s.gate.rightWeight.toRat| ≤ k) :
    |adjointSlope stages i a j| ≤ (1+k)^stages.length*bound := by
  induction stages generalizing i j with
  | nil => simpa [adjointSlope] using inputBound j (by simpa)
  | cons s stages ih =>
    have head := stageBound s List.mem_cons_self
    have tail (stage : SlopeStage) (h : stage ∈ stages) :=
      stageBound stage (List.mem_cons_of_mem _ h)
    have restBound (l : Nat) (h : l < i+1+stages.length) : |a l| ≤ bound := by
      apply inputBound
      simp only [List.length_cons]
      omega
    have restI := ih (i+1) i (Nat.lt_succ_self i) restBound tail
    have restJ := ih (i+1) j (inside.trans (Nat.lt_succ_self i)) restBound tail
    have next := adjointStep_abs_le s.gate s.slopes.mean k ((1+k)^stages.length*bound) i j
      head.1.1 head.1.2 head.2 (adjointSlope stages (i+1) a) restI restJ
    have factor : (1+k)*((1+k)^stages.length*bound) = (1+k)^(stages.length+1)*bound := by
      rw [pow_succ]
      ring
    simpa only [adjointSlope, List.length_cons, factor] using next

end TFNP.QuadraticKKT.Backpropagation
