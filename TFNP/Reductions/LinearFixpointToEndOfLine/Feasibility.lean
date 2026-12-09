import TFNP.Reductions.LinearFixpointToEndOfLine.BasisRounding
import TFNP.Reductions.LinearFixpointToEndOfLine.PivotBasis
import TFNP.Reductions.LinearFixpointToEndOfLine.SlackGap

/-!
# Recovering feasibility from a small residual

Keep the inequalities already satisfied by the sample and make the approximate
equalities exact. An empty slack band determines the constraints whose rows
are used in the correction.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

/-- The correction on a supplied basis is feasible when the selected
threshold lies in the allowed range and its band is empty. -/
theorem basisPoint_of_separated_sample {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (equations : Fin m → Prop) (width : Nat)
    (bounded : ∀ i j, (A i j).natAbs ≤ 2^width)
    (tol factor threshold : Rat) (positive : 0 < tol) (large : tol ≤ threshold)
    (thetaBound : threshold ≤ tol * factor^m)
    (amplification : (n : Rat) * (2 : Rat)^width * ((n : Rat) * (2 : Rat)^((n + width) * n)) ≤ factor)
    (tolSmall : ((n : Rat) + 1) * (2 : Rat)^((n + width) * n) * (tol * factor^m) < 1)
    (approximate : ∀ i, equations i → |(rhs i : Rat) - rowValue (A i) sample| ≤ tol)
    (feasible : ∀ i, ¬ equations i → rowValue (A i) sample ≤ rhs i)
    (gap : ∀ i, (rhs i : Rat) - rowValue (A i) sample ≤ threshold ∨
      factor * threshold < (rhs i : Rat) - rowValue (A i) sample)
    (rankBound : r ≤ n) (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n)
    (nonzero : (A.submatrix rows cols).det ≠ 0)
    (basisNear : ∀ k, |(rhs (rows k) : Rat) - rowValue (A (rows k)) sample| ≤ threshold)
    (span : ∀ i, |(rhs i : Rat) - rowValue (A i) sample| ≤ threshold →
      ∃ α : Fin r → Rat, ∀ j, (A i j : Rat) = ∑ k, α k * (A (rows k) j : Rat)) :
    let point := basisPoint A rhs sample rows cols
    (∀ i, rowValue (A i) point ≤ rhs i) ∧ ∀ i, equations i → rowValue (A i) point = rhs i := by
  classical
  let slack := fun i => (rhs i : Rat) - rowValue (A i) sample
  let tight := fun i => |slack i| ≤ threshold
  have thetaPos : 0 < threshold := positive.trans_le large
  have rLe : (r : Rat) ≤ n := by exact_mod_cast rankBound
  let C : Nat → Rat := fun d => (2 : Rat)^((d + width) * d)
  have Cpos (d : Nat) : 0 ≤ C d := pow_nonneg (by decide) _
  have Cbound : C r ≤ C n := by
    apply pow_le_pow_right₀ (by decide : (1 : Rat) ≤ 2)
    exact Nat.mul_le_mul (Nat.add_le_add_right rankBound _) rankBound
  have tightEq (i : Fin m) (ei : equations i) : tight i := (approximate i ei).trans large
  have stability : ((r : Rat) + 1) * C r * threshold < 1 := by
    apply lt_of_le_of_lt _ tolSmall
    have coeff : ((r : Rat) + 1) * C r ≤ ((n : Rat) + 1) * C n :=
      mul_le_mul (add_le_add rLe (le_refl (1 : Rat))) Cbound (Cpos r) (by positivity)
    exact mul_le_mul coeff thetaBound thetaPos.le (mul_nonneg (by positivity) (Cpos n))
  have movement : (n : Rat) * (2 : Rat)^width * ((r : Rat) * C r * threshold) ≤ factor * threshold := by
    have coeff : (r : Rat) * C r ≤ (n : Rat) * C n := mul_le_mul rLe Cbound (Cpos r) (Nat.cast_nonneg _)
    have total := (mul_le_mul_of_nonneg_left coeff (show 0 ≤ (n : Rat) * (2 : Rat)^width by positivity)).trans
      amplification
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right total thetaPos.le
  have separated (i : Fin m) :
      tight i ∨ (n : Rat) * (2 : Rat)^width * ((r : Rat) * C r * threshold) < slack i := by
    by_cases ei : equations i
    · exact Or.inl (tightEq i ei)
    · rcases gap i with near | far
      · have nonnegative : 0 ≤ slack i := sub_nonneg.mpr (feasible i ei)
        refine Or.inl ?_
        change |slack i| ≤ threshold
        rwa [abs_of_nonneg nonnegative]
      · exact Or.inr (movement.trans_lt far)
  obtain ⟨inequalities, exactRows⟩ := basis_rounding A rhs sample rows cols width threshold thetaPos.le
    bounded nonzero basisNear span stability separated
  exact ⟨inequalities, fun i ei => exactRows i (tightEq i ei)⟩

/-- Recover feasibility from a rational sample once its equality residual
is small relative to the dimensions and integer coefficient bound. -/
theorem feasible_of_small_residual {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (equations : Fin m → Prop) (width : Nat)
    (bounded : ∀ i j, (A i j).natAbs ≤ 2^width)
    (tol factor : Rat) (positive : 0 < tol) (grows : 1 < factor)
    (amplification : (n : Rat) * (2 : Rat)^width * ((n : Rat) * (2 : Rat)^((n + width) * n)) ≤ factor)
    (tolSmall : ((n : Rat) + 1) * (2 : Rat)^((n + width) * n) * (tol * factor^m) < 1)
    (approximate : ∀ i, equations i → |(rhs i : Rat) - rowValue (A i) sample| ≤ tol)
    (feasible : ∀ i, ¬ equations i → rowValue (A i) sample ≤ rhs i) :
    ∃ point : Fin n → Rat, (∀ i, rowValue (A i) point ≤ rhs i) ∧
      ∀ i, equations i → rowValue (A i) point = rhs i := by
  classical
  let slack := fun i => (rhs i : Rat) - rowValue (A i) sample
  let slacks := (List.finRange m).map slack
  obtain ⟨k, kr, gap⟩ := LinearFixpoint.exists_slack_gap slacks tol factor positive grows
  let threshold := tol * factor^k
  have stepBound : k ≤ m := by simpa only [slacks, List.length_map, List.length_finRange] using kr
  have large : tol ≤ threshold := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) grows.le) positive.le
  have thetaBound : threshold ≤ tol * factor^m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ grows.le stepBound) positive.le
  let tight := fun i => |slack i| ≤ threshold
  obtain ⟨r, rankBound, rows, cols, nonzero, basisNear, span⟩ := exists_pivot_basis A tight
  have separated (i : Fin m) : slack i ≤ threshold ∨ factor * threshold < slack i := by
    have member : slack i ∈ slacks := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have h := gap (slack i) member
    rwa [show tol * factor ^ (k + 1) = factor * threshold by unfold threshold; rw [pow_succ]; ring] at h
  exact ⟨basisPoint A rhs sample rows cols,
    basisPoint_of_separated_sample A rhs sample equations width bounded tol factor threshold positive large
      thetaBound amplification tolSmall approximate feasible separated rankBound rows cols nonzero basisNear span⟩



/-- A power of two large enough to dominate the effect of a basis
correction on any row. Its exponent is polynomial in the dimensions and
the coefficient width. -/
def amplificationExponent (columns width : Nat) : Nat :=
  (columns + width) * columns + width + 2 * columns + 2

/-- Precision needed before making the approximate equalities exact. -/
def sampleTolerance (rows columns width : Nat) : Rat :=
  1 / (2 : Rat) ^ ((rows + 1) * amplificationExponent columns width + 1)

theorem sampleTolerance_pos (rows columns width : Nat) : 0 < sampleTolerance rows columns width :=
  div_pos one_pos (pow_pos (by decide) _)

/-- The prescribed dyadic precision leaves enough room for the slack
bands and makes every basis correction smaller than the next band. -/
theorem sampleBandParameters (m n width : Nat) :
    let factor := (2 : Rat)^amplificationExponent n width
    1 < factor ∧
      (n : Rat) * (2 : Rat)^width * ((n : Rat) * (2 : Rat)^((n + width) * n)) ≤ factor ∧
      ((n : Rat) + 1) * (2 : Rat)^((n + width) * n) * (sampleTolerance m n width * factor^m) < 1 ∧
      sampleTolerance m n width = 1 / (2 * factor^(m+1)) := by
  let e := (n + width) * n
  let h := amplificationExponent n width
  let factor := (2 : Rat)^h
  have monotone : Monotone (fun k : Nat => (2 : Rat)^k) :=
    fun _ _ h => pow_le_pow_right₀ (by decide : (1 : Rat) ≤ 2) h
  have factorLarge : (2 : Rat) ≤ factor := by
    have positive : 1 ≤ h := by unfold h amplificationExponent; omega
    simpa only [pow_one] using monotone positive
  have factorPos : 0 < factor := lt_of_lt_of_le (by decide) factorLarge
  have nBound : (n : Rat) + 1 ≤ (2 : Rat)^n := by
    have less : n + 1 ≤ 2^n := Nat.lt_two_pow_self
    exact_mod_cast less
  have count : (n : Rat) ≤ (2 : Rat)^n := (le_add_of_nonneg_right (by decide : (0 : Rat) ≤ 1)).trans nBound
  have Cnonnegative : (0 : Rat) ≤ (2 : Rat)^e := pow_nonneg (by decide) _
  have cap : (n : Rat) * (2 : Rat)^width * ((n : Rat) * (2 : Rat)^e) ≤ factor := by
    calc
      _ ≤ ((2 : Rat)^n * (2 : Rat)^width) * ((2 : Rat)^n * (2 : Rat)^e) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right count (by positivity))
          (mul_le_mul_of_nonneg_right count Cnonnegative) (by positivity) (by positivity)
      _ = (2 : Rat)^((n + width) + (n + e)) := by simp only [pow_add]
      _ ≤ factor := monotone (by unfold h amplificationExponent e; omega)
  have coeff : ((n : Rat) + 1) * (2 : Rat)^e ≤ factor := by
    calc
      _ ≤ (2 : Rat)^n * (2 : Rat)^e := mul_le_mul_of_nonneg_right nBound Cnonnegative
      _ = (2 : Rat)^(n + e) := (pow_add ..).symm
      _ ≤ factor := monotone (by unfold h amplificationExponent e; omega)
  have tolEq : sampleTolerance m n width = 1 / (2 * factor^(m + 1)) := by
    unfold sampleTolerance factor
    change 1 / (2 : Rat)^((m + 1) * h + 1) = _
    rw [Nat.mul_comm (m+1) h, pow_add, pow_one, pow_mul, mul_comm]
  have small : ((n : Rat) + 1) * (2 : Rat)^e * (sampleTolerance m n width * factor^m) < 1 := by
    calc
      _ ≤ factor * (sampleTolerance m n width * factor^m) :=
        mul_le_mul_of_nonneg_right coeff (mul_nonneg (sampleTolerance_pos ..).le (pow_nonneg factorPos.le _))
      _ = factor^(m + 1) / (2 * factor^(m + 1)) := by rw [tolEq, pow_succ]; ring
      _ < 1 := (div_lt_iff₀ (mul_pos (by decide) (pow_pos factorPos (m+1)))).mpr (by
        rw [one_mul]
        have p := pow_pos factorPos (m+1)
        linarith)
  exact ⟨((by decide : (1 : Rat) < 2).trans_le factorLarge), cap, small, tolEq⟩

theorem feasible_of_sample {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (equations : Fin m → Prop) (width : Nat)
    (bounded : ∀ i j, (A i j).natAbs ≤ 2^width)
    (approximate : ∀ i, equations i → |(rhs i : Rat) - rowValue (A i) sample| ≤ sampleTolerance m n width)
    (feasible : ∀ i, ¬ equations i → rowValue (A i) sample ≤ rhs i) :
    ∃ point : Fin n → Rat, (∀ i, rowValue (A i) point ≤ rhs i) ∧
      ∀ i, equations i → rowValue (A i) point = rhs i := by
  let factor := (2 : Rat)^amplificationExponent n width
  obtain ⟨grows, cap, small, _⟩ := sampleBandParameters m n width
  exact feasible_of_small_residual A rhs sample equations width bounded (sampleTolerance m n width) factor
    (sampleTolerance_pos ..) grows cap small approximate feasible

end TFNP.LinearSystem
