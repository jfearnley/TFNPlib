module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TFNP.Data.RationalScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size of rational solutions of integer linear systems

A nonsingular active set gives a rational point by Cramer's rule.
The Leibniz formula bounds both determinants in each coordinate.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

public section

theorem det_natAbs_le {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (limit : Nat)
    (bounded : ∀ i j, (A i j).natAbs ≤ limit) : A.det.natAbs ≤ n.factorial * limit^n := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), limit^n := by
      apply Finset.sum_le_sum
      intro σ _
      have sign : (↑(Equiv.Perm.sign σ) : Int).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Int.natAbs_mul]
      change (↑(Equiv.Perm.sign σ) : Int).natAbs * (∏ i, A (σ i) i).natAbs ≤ limit^n
      rw [sign, one_mul, Int.natAbs_prod]
      have prod : (∏ i : Fin n, (A (σ i) i).natAbs) ≤ ∏ _ : Fin n, limit :=
        Finset.prod_le_prod (fun j _ => bounded (σ j) j)
      simpa using prod
    _ = n.factorial * limit^n := by simp [Fintype.card_perm]

theorem determinantBound_le_power (n width : Nat) : n.factorial * (2^width)^n ≤ 2^((n + width) * n) := by
  have nBound : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  have factorial := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left nBound n)
  calc
    n.factorial * (2^width)^n ≤ (2^n)^n * (2^width)^n := Nat.mul_le_mul_right _ factorial
    _ = 2^((n + width) * n) := by rw [Nat.add_mul, pow_add, pow_mul, pow_mul]

private theorem fraction_fields (a b : Int) (nonzero : b ≠ 0) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs ∧ (Rat.divInt a b).den ≤ b.natAbs := by
  have sign : b.sign.natAbs ≤ 1 := by
    cases b with
    | ofNat k => cases k <;> simp [Int.sign]
    | negSucc k => simp [Int.sign]
  constructor
  · rw [Rat.num_divInt]
    exact (Int.natAbs_ediv_le_natAbs ..).trans (by
      rw [Int.natAbs_mul]
      simpa only [one_mul] using Nat.mul_le_mul_right a.natAbs sign)
  · rw [Rat.den_divInt, ite_eq_right (by exact nonzero)]
    exact Nat.div_le_self ..

theorem solution_eq_determinants {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (b : Fin n → Int)
    (point : Fin n → Rat) (nonzero : A.det ≠ 0)
    (solution : A.map (Int.castRingHom Rat) *ᵥ point = fun i => (b i : Rat)) (i : Fin n) :
    point i = Rat.divInt (A.updateCol i b).det A.det := by
  let cast := Int.castRingHom Rat
  let M := A.map cast
  let rhs := fun j => (b j : Rat)
  have update : M.updateCol i rhs = (A.updateCol i b).map cast := by
    ext j k
    by_cases same : k = i <;> simp [M, rhs, same, cast]
  have mapDen : M.det = (A.det : Rat) := (cast.map_det A).symm
  have multiplied : ((A.updateCol i b).det : Rat) = M.det * point i := by
    calc
      _ = (M.updateCol i rhs).det := by rw [update]; exact cast.map_det _
      _ = M.cramer rhs i := (Matrix.cramer_apply M rhs i).symm
      _ = (M.adjugate *ᵥ (M *ᵥ point)) i := by rw [Matrix.cramer_eq_adjugate_mulVec, solution]
      _ = M.det * point i := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
  have den : (A.det : Rat) ≠ 0 := by exact_mod_cast nonzero
  rw [Rat.divInt_eq_div, eq_div_iff den, mul_comm, ← mapDen]
  exact multiplied.symm

theorem solution_fields_le {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (b : Fin n → Int)
    (point : Fin n → Rat) (nonzero : A.det ≠ 0) (width : Nat)
    (coefficients : ∀ i j, (A i j).natAbs ≤ 2^width) (constants : ∀ i, (b i).natAbs ≤ 2^width)
    (solution : A.map (Int.castRingHom Rat) *ᵥ point = fun i => (b i : Rat)) (i : Fin n) :
    (point i).num.natAbs ≤ 2^((n + width) * n) ∧ (point i).den ≤ 2^((n + width) * n) := by
  have numeratorBound : ∀ j k, ((A.updateCol i b) j k).natAbs ≤ 2^width := by
    intro j k
    by_cases same : k = i
    · simpa only [Matrix.updateCol_apply, same, ↓reduceIte] using constants j
    · simpa only [Matrix.updateCol_apply, same, ↓reduceIte] using coefficients j k
  rw [solution_eq_determinants A b point nonzero solution i]
  obtain ⟨num, den⟩ := fraction_fields (A.updateCol i b).det A.det nonzero
  exact ⟨num.trans ((det_natAbs_le _ _ numeratorBound).trans (determinantBound_le_power n width)),
    den.trans ((det_natAbs_le _ _ coefficients).trans (determinantBound_le_power n width))⟩


/-- A denominator common to the coefficients and constant in one row. -/
def rowDenominator {n : Nat} (row : Fin n → Rat) (rhs : Rat) : Nat :=
  rhs.den * ∏ i, (row i).den

theorem rowDenominator_pos {n : Nat} (row : Fin n → Rat) (rhs : Rat) :
    0 < rowDenominator row rhs := by
  apply Nat.mul_pos rhs.den_pos
  have prod : (∏ _ : Fin n, (1 : Nat)) ≤ ∏ i, (row i).den :=
    Finset.prod_le_prod (fun i _ => (row i).den_pos)
  exact Nat.lt_of_succ_le (by simpa using prod)

theorem rowDenominator_le {n : Nat} (row : Fin n → Rat) (rhs : Rat) (width : Nat)
    (rowBound : ∀ i, (row i).den ≤ 2^width) (rhsBound : rhs.den ≤ 2^width) :
    rowDenominator row rhs ≤ (2^width)^(n + 1) := by
  have prod : (∏ i, (row i).den) ≤ ∏ _ : Fin n, 2^width :=
    Finset.prod_le_prod (fun i _ => rowBound i)
  have h : (∏ i, (row i).den) ≤ (2^width)^n := by simpa using prod
  simpa only [rowDenominator, pow_succ, mul_comm ((2^width)^n)] using Nat.mul_le_mul rhsBound h

/-- Clearing the common denominator preserves every weak inequality in the row. -/
theorem row_le_iff_integer {n : Nat} (row : Fin n → Rat) (rhs : Rat) (point : Fin n → Rat) :
    (∑ i, (scaleToInteger (rowDenominator row rhs) (row i) : Rat) * point i) ≤
      (scaleToInteger (rowDenominator row rhs) rhs : Rat) ↔ (∑ i, row i * point i) ≤ rhs := by
  let den := rowDenominator row rhs
  have pos : (0 : Rat) < den := by exact_mod_cast rowDenominator_pos row rhs
  have scaleRow (i : Fin n) : (scaleToInteger den (row i) : Rat) = (den : Rat) * row i := by
    apply scaleToInteger_correct
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have scaleRhs : (scaleToInteger den rhs : Rat) = (den : Rat) * rhs :=
    scaleToInteger_correct den rhs (dvd_mul_right ..)
  change (∑ i, (scaleToInteger den (row i) : Rat) * point i) ≤ (scaleToInteger den rhs : Rat) ↔ _
  simp only [scaleRow, scaleRhs, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ pos


theorem scaledEntry_le_power {n : Nat} (row : Fin n → Rat) (rhs q : Rat) (width : Nat)
    (rowBound : ∀ i, (row i).den ≤ 2^width) (rhsBound : rhs.den ≤ 2^width) (numerator : q.num.natAbs ≤ 2^width) :
    (scaleToInteger (rowDenominator row rhs) q).natAbs ≤ 2^(width * (n + 2)) := by
  calc
    _ ≤ q.num.natAbs * rowDenominator row rhs := scaleToInteger_le _ _
    _ ≤ 2^width * (2^width)^(n + 1) := Nat.mul_le_mul numerator (rowDenominator_le row rhs width rowBound rhsBound)
    _ = 2^(width * (n + 2)) := by rw [← pow_succ', ← pow_mul]

/-- A nonnegative coordinate at a nonsingular basis must vanish when it
lies strictly below the reciprocal of the denominator bound. -/
theorem solution_coordinate_zero_of_small {n : Nat} (A : Matrix (Fin n) (Fin n) Int) (b : Fin n → Int)
    (point : Fin n → Rat) (nonzero : A.det ≠ 0) (width : Nat)
    (coefficients : ∀ i j, (A i j).natAbs ≤ 2^width) (constants : ∀ i, (b i).natAbs ≤ 2^width)
    (solution : A.map (Int.castRingHom Rat) *ᵥ point = fun i => (b i : Rat)) (i : Fin n)
    (nonnegative : 0 ≤ point i) (small : point i < 1 / ((2 : Rat)^((n + width) * n))) : point i = 0 := by
  let q := point i
  let scale := (2 : Rat)^((n + width) * n)
  have bound := (solution_fields_le A b point nonzero width coefficients constants solution i).2
  have denBound : (q.den : Rat) ≤ scale := by
    unfold scale
    exact_mod_cast bound
  have scalePos : 0 < scale := pow_pos (by decide) _
  have smallProd : q * scale < 1 := (lt_div_iff₀ scalePos).mp small
  have qden : (0 : Rat) < q.den := by exact_mod_cast q.den_pos
  have identity : q * (q.den : Rat) = q.num := by
    calc
      q * (q.den : Rat) = (((q.num : Int) : Rat) / q.den) * q.den :=
        congrArg (fun r : Rat => r * q.den) q.num_div_den.symm
      _ = q.num := div_mul_cancel₀ _ qden.ne'
  by_contra notZero
  have qPositive : 0 < q := lt_of_le_of_ne nonnegative (Ne.symm notZero)
  have numPositive : 0 < q.num := Rat.num_pos.mpr qPositive
  have one : (1 : Rat) ≤ q.num := by exact_mod_cast numPositive
  have prod := mul_le_mul_of_nonneg_left denBound nonnegative
  rw [identity] at prod
  exact (not_lt_of_ge (one.trans prod)) smallProd


/-- An integral dependence between rows also holds between their right-hand
sides if the integral discrepancy is forced to have magnitude below one. -/
theorem rhs_exact_of_small_residual {n : Nat} (d : Int) (weights rhs : Fin n → Int) (target : Int)
    (basisAt : Fin n → Rat) (targetAt tol : Rat)
    (dependence : (d : Rat) * targetAt = ∑ i, (weights i : Rat) * basisAt i)
    (basisResidual : ∀ i, |(rhs i : Rat) - basisAt i| ≤ tol) (targetResidual : |(target : Rat) - targetAt| ≤ tol)
    (small : (|(d : Rat)| + ∑ i, |(weights i : Rat)|) * tol < 1) :
    d * target = ∑ i, weights i * rhs i := by
  let discrepancy : Int := d * target - ∑ i, weights i * rhs i
  have cast : (discrepancy : Rat) =
      (d : Rat) * ((target : Rat) - targetAt) - ∑ i, (weights i : Rat) * ((rhs i : Rat) - basisAt i) := by
    simp only [discrepancy, Int.cast_sub, Int.cast_mul, Int.cast_sum, mul_sub, Finset.sum_sub_distrib, dependence]
    ring
  have combined : (∑ i, |(weights i : Rat) * ((rhs i : Rat) - basisAt i)|) ≤ (∑ i, |(weights i : Rat)|) * tol := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (basisResidual i) (abs_nonneg _)
  have bound : |(discrepancy : Rat)| < 1 := by
    rw [cast]
    apply lt_of_le_of_lt (abs_sub _ _)
    apply lt_of_le_of_lt _ small
    rw [add_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left targetResidual (abs_nonneg _))
      ((Finset.abs_sum_le_sum_abs _ _).trans combined)
  have convert : (discrepancy.natAbs : Rat) = |(discrepancy : Rat)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have natSmall : discrepancy.natAbs < 1 := by
    rw [← convert] at bound
    exact_mod_cast bound
  have zero : discrepancy = 0 := Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp natSmall)
  exact sub_eq_zero.mp zero

/-- The change in the pivot coordinates that cancels the basis residual. -/
noncomputable def correction {n : Nat} (basis : Matrix (Fin n) (Fin n) Int) (residual : Fin n → Rat) : Fin n → Rat :=
  (↑basis.det : Rat)⁻¹ • (basis.adjugate.map (Int.castRingHom Rat) *ᵥ residual)

theorem correction_solves {n : Nat} (basis : Matrix (Fin n) (Fin n) Int) (residual : Fin n → Rat)
    (nonzero : basis.det ≠ 0) :
    basis.map (Int.castRingHom Rat) *ᵥ correction basis residual = residual := by
  let f := Int.castRingHom Rat
  let M := basis.map f
  have maps := f.map_adjugate basis
  have det := f.map_det basis
  change basis.adjugate.map f = M.adjugate at maps
  change (basis.det : Rat) = M.det at det
  have positive : (basis.det : Rat) ≠ 0 := by exact_mod_cast nonzero
  change M *ᵥ ((↑basis.det : Rat)⁻¹ • (basis.adjugate.map f *ᵥ residual)) = _
  rw [maps, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, ← det]
  change ((↑basis.det : Rat)⁻¹ * (basis.det : Rat)) • residual = _
  rw [inv_mul_cancel₀ positive, one_smul]

private theorem adjugate_natAbs_le {n : Nat} (basis : Matrix (Fin n) (Fin n) Int)
    (width : Nat) (bounded : ∀ i j, (basis i j).natAbs ≤ 2^width) (i j : Fin n) :
    (basis.adjugate i j).natAbs ≤ 2^((n + width) * n) := by
  rw [Matrix.adjugate_apply]
  apply (det_natAbs_le _ _ ?_).trans (determinantBound_le_power n width)
  intro a b
  by_cases row : a = j
  · subst a
    have one : 1 ≤ 2^width := Nat.one_le_pow _ _ (by decide)
    by_cases column : b = i
    · subst b
      simpa [Matrix.updateRow_apply] using one
    · simp [Matrix.updateRow_apply, Pi.single_eq_of_ne column]
  · simpa [Matrix.updateRow_apply, row] using bounded a b

/-- The correction is small when the integral basis has small coefficients
and the sampled residual is small. -/
theorem correction_abs_le {n : Nat} (basis : Matrix (Fin n) (Fin n) Int) (residual : Fin n → Rat)
    (nonzero : basis.det ≠ 0) (width : Nat) (bounded : ∀ i j, (basis i j).natAbs ≤ 2^width)
    (tol : Rat) (close : ∀ j, |residual j| ≤ tol) (i : Fin n) :
    |correction basis residual i| ≤ (n : Rat) * (2 : Rat)^((n + width) * n) * tol := by
  let C := (2 : Rat)^((n + width) * n)
  have absDet : (1 : Rat) ≤ |(basis.det : Rat)| := by
    have integer : 1 ≤ basis.det.natAbs := Int.natAbs_pos.mpr nonzero
    have lifted : (1 : Rat) ≤ (basis.det.natAbs : Rat) := by exact_mod_cast integer
    rwa [Nat.cast_natAbs, Int.cast_abs] at lifted
  have magnitude : |(↑basis.det : Rat)⁻¹| ≤ 1 := by
    have dn : (basis.det : Rat) ≠ 0 := by exact_mod_cast nonzero
    calc
      |(↑basis.det : Rat)⁻¹| = 1 * |(↑basis.det : Rat)⁻¹| := (one_mul _).symm
      _ ≤ |(basis.det : Rat)| * |(↑basis.det : Rat)⁻¹| := mul_le_mul_of_nonneg_right absDet (abs_nonneg _)
      _ = 1 := by rw [← abs_mul, mul_inv_cancel₀ dn, abs_one]
  let M := basis.adjugate.map (Int.castRingHom Rat)
  have coeff (j : Fin n) : |M i j| ≤ C := by
    have small := adjugate_natAbs_le basis width bounded i j
    have lifted : ((basis.adjugate i j).natAbs : Rat) ≤ C := by unfold C; exact_mod_cast small
    change |(basis.adjugate i j : Rat)| ≤ C
    rwa [Nat.cast_natAbs, Int.cast_abs] at lifted
  have product : |(M *ᵥ residual) i| ≤ (n : Rat) * C * tol := by
    rw [Matrix.mulVec, dotProduct]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, C * tol := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (coeff j) (close j) (abs_nonneg _) (pow_nonneg (by decide) _)
      _ = _ := by simp [mul_assoc]
  change |(↑basis.det : Rat)⁻¹ * (M *ᵥ residual) i| ≤ _
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul magnitude product (abs_nonneg _) (by decide : (0 : Rat) ≤ 1)


@[expose] def rowValue {n : Nat} (row : Fin n → Int) (point : Fin n → Rat) : Rat :=
  ∑ j, (row j : Rat) * point j

/-- A rational row dependence can be written with integer weights bounded
by determinants of the pivot submatrix and one replaced column. -/
theorem integral_span_relation {r n : Nat} (rows : Matrix (Fin r) (Fin n) Int) (target : Fin n → Int)
    (cols : Fin r → Fin n) (width : Nat)
    (rowBound : ∀ i j, (rows i j).natAbs ≤ 2^width) (targetBound : ∀ j, (target j).natAbs ≤ 2^width)
    (nonzero : ((rows.submatrix id cols).transpose).det ≠ 0)
    (span : ∃ α : Fin r → Rat, ∀ j, (target j : Rat) = ∑ i, α i * (rows i j : Rat)) :
    let basis := (rows.submatrix id cols).transpose
    ∃ weights : Fin r → Int, (∀ i, (weights i).natAbs ≤ 2^((r + width) * r)) ∧
      ∀ p, (basis.det : Rat) * rowValue target p = ∑ i, (weights i : Rat) * rowValue (rows i) p := by
  obtain ⟨α, span⟩ := span
  let basis := (rows.submatrix id cols).transpose
  let d := basis.det
  let rhs := fun i => target (cols i)
  let weights := fun i => (basis.updateCol i rhs).det
  have solution : basis.map (Int.castRingHom Rat) *ᵥ α = fun i => (rhs i : Rat) := by
    funext j
    change (∑ i, (rows i (cols j) : Rat) * α i) = (target (cols j) : Rat)
    rw [span]
    exact Finset.sum_congr rfl fun i _ => mul_comm ..
  have determinant : (d : Rat) ≠ 0 := by exact_mod_cast nonzero
  have cancellation (i : Fin r) : (d : Rat) * α i = weights i := by
    rw [solution_eq_determinants basis rhs α nonzero solution i, Rat.divInt_eq_div]
    exact (mul_div_cancel₀ _ determinant).trans (by rfl)
  have pointwise (j : Fin n) : (d : Rat) * (target j : Rat) = ∑ i, (weights i : Rat) * (rows i j : Rat) := by
    rw [span j, Finset.mul_sum]
    simp only [← mul_assoc, cancellation]
  have wBound (i : Fin r) : (weights i).natAbs ≤ 2^((r + width) * r) := by
    apply (det_natAbs_le (basis.updateCol i rhs) (2^width) ?_).trans (determinantBound_le_power r width)
    intro a b
    by_cases h : b = i
    · simpa only [Matrix.updateCol_apply, h, ↓reduceIte, rhs] using targetBound (cols a)
    · simpa only [Matrix.updateCol_apply, h, ↓reduceIte, basis, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        using rowBound b (cols a)
  refine ⟨weights, wBound, ?_⟩
  intro p
  change (d : Rat) * rowValue target p = ∑ i, (weights i : Rat) * rowValue (rows i) p
  calc
    _ = ∑ j, ((d : Rat) * (target j : Rat)) * p j := by rw [rowValue, Finset.mul_sum]; simp only [mul_assoc]
    _ = ∑ j, ∑ i, (weights i : Rat) * ((rows i j : Rat) * p j) := by
      simp_rw [pointwise, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp only [rowValue, Finset.mul_sum]

end

end TFNP.LinearSystem
