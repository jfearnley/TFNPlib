import TFNP.Reductions.LinearFixpointToEndOfLine.Feasibility

/-!
# Explicit feasibility precision for rational rows

Clear each row with a positive common denominator. Divide the original
tolerance by an upper bound on those denominators so the scaled sample
meets the integer feasibility theorem.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

def rationalSampleTolerance (rows columns width : Nat) : Rat :=
  sampleTolerance rows columns (width * (columns + 2)) / (2 : Rat)^(width * (columns + 1))

private theorem cleared_sum {n : Nat} (coefficients : Fin n → Rat) (rhs : Rat) (point : Fin n → Rat) :
    rowValue (fun j => scaleToInteger (rowDenominator coefficients rhs) (coefficients j)) point =
      (rowDenominator coefficients rhs : Rat) * ∑ j, coefficients j * point j := by
  let d := rowDenominator coefficients rhs
  have exact (j : Fin n) : (scaleToInteger d (coefficients j) : Rat) = (d : Rat) * coefficients j := by
    apply scaleToInteger_correct
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  change rowValue (fun j => scaleToInteger d (coefficients j)) point = (d : Rat) * _
  simp only [rowValue, exact, mul_assoc, Finset.mul_sum]

/-- At the stated rational precision, every approximately feasible sample
with exact weak inequalities admits a point satisfying the equalities too. -/
theorem feasible_of_rational_sample {m n : Nat} (A : Matrix (Fin m) (Fin n) Rat) (rhs : Fin m → Rat)
    (sample : Fin n → Rat) (equations : Fin m → Prop) (width : Nat)
    (coefficients : ∀ i j, (A i j).num.natAbs ≤ 2^width ∧ (A i j).den ≤ 2^width)
    (constants : ∀ i, (rhs i).num.natAbs ≤ 2^width ∧ (rhs i).den ≤ 2^width)
    (approximate : ∀ i, equations i → |rhs i - ∑ j, A i j * sample j| ≤ rationalSampleTolerance m n width)
    (feasible : ∀ i, ¬ equations i → ∑ j, A i j * sample j ≤ rhs i) :
    ∃ point : Fin n → Rat, (∀ i, ∑ j, A i j * point j ≤ rhs i) ∧
      ∀ i, equations i → ∑ j, A i j * point j = rhs i := by
  let d := fun i => rowDenominator (A i) (rhs i)
  let B : Matrix (Fin m) (Fin n) Int := Matrix.of fun i j => scaleToInteger (d i) (A i j)
  let c : Fin m → Int := fun i => scaleToInteger (d i) (rhs i)
  have dPos (i : Fin m) : (0 : Rat) < d i := by exact_mod_cast rowDenominator_pos (A i) (rhs i)
  have denBound (i : Fin m) : (d i : Rat) ≤ (2 : Rat)^(width * (n+1)) := by
    have h : d i ≤ 2^(width*(n+1)) := by
      rw [pow_mul]
      exact rowDenominator_le (A i) (rhs i) width (fun j => (coefficients i j).2) (constants i).2
    exact_mod_cast h
  have scaled (i : Fin m) (point : Fin n → Rat) :
      rowValue (B i) point = (d i : Rat) * ∑ j, A i j * point j := cleared_sum (A i) (rhs i) point
  have scaledRhs (i : Fin m) : (c i : Rat) = (d i : Rat) * rhs i :=
    scaleToInteger_correct (d i) (rhs i) (dvd_mul_right ..)
  have bounds (i : Fin m) (j : Fin n) : (B i j).natAbs ≤ 2^(width * (n+2)) :=
    scaledEntry_le_power (A i) (rhs i) (A i j) width (fun k => (coefficients i k).2) (constants i).2
      (coefficients i j).1
  have approx (i : Fin m) (eq : equations i) :
      |(c i : Rat) - rowValue (B i) sample| ≤ sampleTolerance m n (width*(n+2)) := by
    rw [scaledRhs, scaled, ← mul_sub, abs_mul, abs_of_pos (dPos i)]
    calc
      _ ≤ (2 : Rat)^(width*(n+1)) * rationalSampleTolerance m n width :=
        mul_le_mul (denBound i) (approximate i eq) (abs_nonneg _) (pow_nonneg (by decide) _)
      _ = _ := by
        unfold rationalSampleTolerance
        rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (by decide : (2 : Rat) ≠ 0))]
  have feasibleB (i : Fin m) (eq : ¬ equations i) : rowValue (B i) sample ≤ c i := by
    rw [scaled, scaledRhs]
    exact mul_le_mul_of_nonneg_left (feasible i eq) (dPos i).le
  obtain ⟨point, inequalities, exactRows⟩ := feasible_of_sample B c sample equations (width*(n+2)) bounds approx feasibleB
  refine ⟨point, ?_, ?_⟩
  · intro i
    have h := inequalities i
    rw [scaled, scaledRhs] at h
    exact (mul_le_mul_iff_right₀ (dPos i)).mp h
  · intro i eq
    have h := exactRows i eq
    rw [scaled, scaledRhs] at h
    exact mul_left_cancel₀ (dPos i).ne' h

end TFNP.LinearSystem
