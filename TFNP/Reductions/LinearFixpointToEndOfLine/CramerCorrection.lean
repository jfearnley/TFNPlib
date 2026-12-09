module

public import TFNP.Reductions.LinearFixpointToEndOfLine.BasisRounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pivot correction from integer determinants

When the sample coordinates share a denominator, the scaled residual of
each basis row is integral. Cramer's rule then uses integer determinants
and one common denominator for the corrected point.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

public section

theorem correction_eq_divInt {r : Nat} (basis : Matrix (Fin r) (Fin r) Int)
    (nums : Fin r → Int) (den : Int) (denNonzero : den ≠ 0) (nonzero : basis.det ≠ 0)
    (j : Fin r) :
    correction basis (fun k => Rat.divInt (nums k) den) j =
      Rat.divInt (basis.updateCol j nums).det (den * basis.det) := by
  let residual := fun k => Rat.divInt (nums k) den
  let δ := correction basis residual
  let M := basis.map (Int.castRingHom Rat)
  have d : (den : Rat) ≠ 0 := by exact_mod_cast denNonzero
  have b : (basis.det : Rat) ≠ 0 := by exact_mod_cast nonzero
  have solves : M *ᵥ ((den : Rat) • δ) = fun k => (nums k : Rat) := by
    rw [Matrix.mulVec_smul, correction_solves basis residual nonzero]
    funext k
    change (den : Rat) * Rat.divInt (nums k) den = _
    rw [Rat.divInt_eq_div, mul_comm, div_mul_cancel₀ _ d]
  have eq := solution_eq_determinants basis nums ((den : Rat) • δ) nonzero solves j
  change (den : Rat) * δ j = _ at eq
  change δ j = _
  rw [Rat.divInt_eq_div] at eq ⊢
  rw [Int.cast_mul, eq_div_iff (mul_ne_zero d b)]
  calc
    δ j * ((den : Rat) * basis.det) = ((den : Rat) * δ j) * basis.det := by ring
    _ = ((basis.updateCol j nums).det : Rat) := by rw [eq, div_mul_cancel₀ _ b]

theorem residual_eq_divInt {n : Nat} (row : Fin n → Int) (rhs : Int)
    (nums : Fin n → Int) (den : Int) (nonzero : den ≠ 0) :
    (rhs : Rat) - rowValue row (fun j => Rat.divInt (nums j) den) =
      Rat.divInt (rhs * den - ∑ j, row j * nums j) den := by
  have d : (den : Rat) ≠ 0 := by exact_mod_cast nonzero
  simp only [Rat.divInt_eq_div, rowValue, ← mul_div_assoc, Int.cast_sub, Int.cast_mul, Int.cast_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  field_simp

theorem sample_add_correction_eq_divInt {r : Nat} (basis : Matrix (Fin r) (Fin r) Int)
    (residual : Fin r → Int) (sample den : Int) (denNonzero : den ≠ 0)
    (nonzero : basis.det ≠ 0) (j : Fin r) :
    Rat.divInt sample den + correction basis (fun k => Rat.divInt (residual k) den) j =
      Rat.divInt (sample * basis.det + (basis.updateCol j residual).det) (den * basis.det) := by
  have d : (den : Rat) ≠ 0 := by exact_mod_cast denNonzero
  have b : (basis.det : Rat) ≠ 0 := by exact_mod_cast nonzero
  rw [correction_eq_divInt basis residual den denNonzero nonzero]
  simp only [Rat.divInt_eq_div, Int.cast_mul, Int.cast_add]
  rw [add_div]
  field_simp

/-- The original denominator times the basis determinant suffices for
every coordinate, even when only the pivot coordinates move. -/
theorem basisPoint_common_denominator {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (nums : Fin n → Int) (den : Int) (denNonzero : den ≠ 0)
    (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n) (nonzero : (A.submatrix rows cols).det ≠ 0)
    (j : Fin n) :
    let point := basisPoint A rhs (fun k => Rat.divInt (nums k) den) rows cols
    ((point j).den : Int) ∣ den * (A.submatrix rows cols).det := by
  let B := A.submatrix rows cols
  let scaledResidual (k : Fin r) := rhs (rows k) * den - ∑ t, A (rows k) t * nums t
  dsimp only
  by_cases pivot : ∃ k, cols k = j
  · obtain ⟨k, rfl⟩ := pivot
    have scale (i : Fin r) :
        (rhs (rows i) : Rat) - rowValue (A (rows i)) (fun t => Rat.divInt (nums t) den) =
          Rat.divInt (scaledResidual i) den :=
      residual_eq_divInt (A (rows i)) (rhs (rows i)) nums den denNonzero
    rw [basisPoint_at_pivot, show (fun i => (rhs (rows i) : Rat) -
      rowValue (A (rows i)) (fun t => Rat.divInt (nums t) den)) =
      (fun i => Rat.divInt (scaledResidual i) den) from funext scale]
    exact (sample_add_correction_eq_divInt B scaledResidual (nums (cols k)) den denNonzero nonzero k).symm ▸
      Rat.den_dvd _ _
  · rw [basisPoint_off_pivot _ _ _ _ _ j pivot]
    exact dvd_mul_of_dvd_left (Rat.den_dvd _ _) _

end

end TFNP.LinearSystem
