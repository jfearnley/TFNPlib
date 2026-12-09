module

public import TFNP.Reductions.LinearFixpointToEndOfLine.LinearSystem
import Mathlib.Tactic.Ring

/-!
# Correcting an approximate solution on a chosen basis

Hold the nonpivot coordinates fixed and solve the selected independent
rows exactly. The small-residual bound forces the same equalities on their
dependent rows. The slack separation guarantees the remaining inequalities.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

public section

private noncomputable def onPivotColumns {r n : Nat} (cols : Fin r ↪ Fin n) (δ : Fin r → Rat) : Fin n → Rat :=
  Function.extend cols δ (fun _ => 0)

/-- Correct the basis residual while keeping the other coordinates fixed. -/
noncomputable def basisPoint {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n) : Fin n → Rat :=
  let residual := fun k => (rhs (rows k) : Rat) - rowValue (A (rows k)) sample
  let adjustment := onPivotColumns cols (correction (A.submatrix rows cols) residual)
  fun j => sample j + adjustment j

theorem basisPoint_at_pivot {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n) (j : Fin r) :
    basisPoint A rhs sample rows cols (cols j) = sample (cols j) +
      correction (A.submatrix rows cols) (fun k => (rhs (rows k) : Rat) - rowValue (A (rows k)) sample) j := by
  simp only [basisPoint, onPivotColumns, cols.injective.extend_apply]

theorem basisPoint_off_pivot {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n) (j : Fin n)
    (off : ¬∃ k, cols k = j) : basisPoint A rhs sample rows cols j = sample j := by
  simp only [basisPoint, onPivotColumns, Function.extend_apply' _ _ _ off, add_zero]

private theorem rowValue_onPivotColumns {r n : Nat} (row : Fin n → Int) (cols : Fin r ↪ Fin n)
    (δ : Fin r → Rat) : rowValue row (onPivotColumns cols δ) = ∑ i, (row (cols i) : Rat) * δ i := by
  classical
  unfold rowValue
  calc
    _ = ∑ j ∈ Finset.univ.image cols, (row j : Rat) * onPivotColumns cols δ j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ outside
      have none : ¬∃ i, cols i = j := by
        intro inside
        obtain ⟨i, eq⟩ := inside
        exact outside (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, eq⟩)
      rw [onPivotColumns, Function.extend_apply' _ _ _ none, mul_zero]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ eq => cols.injective eq)]
      simp only [onPivotColumns, cols.injective.extend_apply]

private theorem rowValue_add {n : Nat} (row : Fin n → Int) (x y : Fin n → Rat) :
    rowValue row (fun j => x j + y j) = rowValue row x + rowValue row y := by
  simp only [rowValue, mul_add, Finset.sum_add_distrib]

private theorem rowValue_abs_le {n : Nat} (row : Fin n → Int) (δ : Fin n → Rat) (width : Nat)
    (bounded : ∀ j, (row j).natAbs ≤ 2^width) (cap : Rat) (h : ∀ j, |δ j| ≤ cap) :
    |rowValue row δ| ≤ (n : Rat) * (2 : Rat)^width * cap := by
  unfold rowValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (2 : Rat)^width * cap := by
      apply Finset.sum_le_sum
      intro j _
      have bound : ((row j).natAbs : Rat) ≤ (2 : Rat)^width := by exact_mod_cast bounded j
      rw [Nat.cast_natAbs, Int.cast_abs] at bound
      rw [abs_mul]
      exact mul_le_mul bound (h j) (abs_nonneg _) (pow_nonneg (by decide) _)
    _ = _ := by simp [mul_assoc]

/-- Round a sampled point to an exact feasible point given a nonsingular
basis spanning the nearly tight rows. The correction changes only the
pivot coordinates. -/
theorem basis_rounding {m n r : Nat} (A : Matrix (Fin m) (Fin n) Int) (rhs : Fin m → Int)
    (sample : Fin n → Rat) (rows : Fin r → Fin m) (cols : Fin r ↪ Fin n)
    (width : Nat) (tol : Rat) (tolNonnegative : 0 ≤ tol)
    (bounded : ∀ i j, (A i j).natAbs ≤ 2^width)
    (nonzero : (A.submatrix rows cols).det ≠ 0)
    (basisNear : ∀ k, |(rhs (rows k) : Rat) - rowValue (A (rows k)) sample| ≤ tol)
    (span : ∀ i, |(rhs i : Rat) - rowValue (A i) sample| ≤ tol →
      ∃ α : Fin r → Rat, ∀ j, (A i j : Rat) = ∑ k, α k * (A (rows k) j : Rat))
    (tolSmall : ((r : Rat) + 1) * (2 : Rat)^((r + width) * r) * tol < 1)
    (separated : ∀ i, |(rhs i : Rat) - rowValue (A i) sample| ≤ tol ∨
      (n : Rat) * (2 : Rat)^width * ((r : Rat) * (2 : Rat)^((r + width) * r) * tol) <
        (rhs i : Rat) - rowValue (A i) sample) :
    let exactPoint := basisPoint A rhs sample rows cols
    (∀ i, rowValue (A i) exactPoint ≤ rhs i) ∧
    (∀ i, |(rhs i : Rat) - rowValue (A i) sample| ≤ tol → rowValue (A i) exactPoint = rhs i) := by
  let B := A.submatrix rows cols
  let basisRows := A.submatrix rows id
  let residual := fun k => (rhs (rows k) : Rat) - rowValue (A (rows k)) sample
  let δ := correction B residual
  let Δ := onPivotColumns cols δ
  let z := fun j => sample j + Δ j
  let C := (2 : Rat)^((r + width) * r)
  let cap := (r : Rat) * C * tol
  have Bbound (i j : Fin r) : (B i j).natAbs ≤ 2^width := bounded (rows i) (cols j)
  have adjustment (j : Fin n) : |Δ j| ≤ cap := by
    by_cases pivot : ∃ k, cols k = j
    · obtain ⟨k, rfl⟩ := pivot
      change |Function.extend cols δ (fun _ => 0) (cols k)| ≤ cap
      rw [cols.injective.extend_apply]
      exact correction_abs_le B residual nonzero width Bbound tol basisNear k
    · change |Function.extend cols δ (fun _ => 0) j| ≤ cap
      rw [Function.extend_apply' _ _ _ pivot, abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by decide : (0 : Rat) ≤ 2) _)) tolNonnegative
  have solves := correction_solves B residual nonzero
  have basisSound (k : Fin r) : rowValue (A (rows k)) z = rhs (rows k) := by
    change rowValue (A (rows k)) (fun j => sample j + onPivotColumns cols δ j) = _
    rw [rowValue_add, rowValue_onPivotColumns]
    have kSolves := congrFun solves k
    change (∑ j, (A (rows k) (cols j) : Rat) * δ j) = (rhs (rows k) : Rat) - rowValue (A (rows k)) sample at kSolves
    rw [kSolves]
    ring
  let d := B.transpose.det
  have dNonzero : d ≠ 0 := by simpa only [d, Matrix.det_transpose] using nonzero
  have dRatNonzero : (d : Rat) ≠ 0 := by exact_mod_cast dNonzero
  have dSizeNat : d.natAbs ≤ 2^((r + width) * r) := by
    simp only [d, Matrix.det_transpose]
    exact (det_natAbs_le B _ Bbound).trans (determinantBound_le_power r width)
  have dSize : |(d : Rat)| ≤ C := by
    have cast : (d.natAbs : Rat) ≤ C := by unfold C; exact_mod_cast dSizeNat
    rwa [Nat.cast_natAbs, Int.cast_abs] at cast
  have tightSound (i : Fin m) (tight : |(rhs i : Rat) - rowValue (A i) sample| ≤ tol) :
      rowValue (A i) z = rhs i := by
    obtain ⟨weights, wBounds, relation⟩ := integral_span_relation basisRows (A i) cols width
      (fun a b => bounded (rows a) b) (bounded i) dNonzero (span i tight)
    change ∀ p, (d : Rat) * rowValue (A i) p = ∑ k, (weights k : Rat) * rowValue (A (rows k)) p at relation
    have weightSize (k : Fin r) : |(weights k : Rat)| ≤ C := by
      have lift : ((weights k).natAbs : Rat) ≤ C := by unfold C; exact_mod_cast wBounds k
      rwa [Nat.cast_natAbs, Int.cast_abs] at lift
    have normBound : |(d : Rat)| + ∑ k, |(weights k : Rat)| ≤ ((r : Rat) + 1) * C := by
      have sumBound : ∑ k, |(weights k : Rat)| ≤ ∑ _ : Fin r, C := Finset.sum_le_sum fun k _ => weightSize k
      have actual : ∑ k, |(weights k : Rat)| ≤ (r : Rat) * C := by simpa using sumBound
      rw [add_mul, one_mul, add_comm ((r : Rat) * C) C]
      exact add_le_add dSize actual
    have rhsDep := rhs_exact_of_small_residual d weights (fun k => rhs (rows k)) (rhs i)
      (fun k => rowValue (A (rows k)) sample) (rowValue (A i) sample) tol
      (relation sample) basisNear tight ((mul_le_mul_of_nonneg_right normBound tolNonnegative).trans_lt tolSmall)
    have h : (d : Rat) * (rhs i : Rat) = ∑ k, (weights k : Rat) * (rhs (rows k) : Rat) := by exact_mod_cast rhsDep
    have candidate := relation z
    simp only [basisSound, ← h] at candidate
    exact mul_left_cancel₀ dRatNonzero candidate
  refine ⟨?_, tightSound⟩
  intro i
  rcases separated i with tight | loose
  · exact (tightSound i tight).le
  · have movement := rowValue_abs_le (A i) Δ width (bounded i) cap adjustment
    change (n : Rat) * (2 : Rat)^width * cap < (rhs i : Rat) - rowValue (A i) sample at loose
    have upper := le_abs_self (rowValue (A i) Δ)
    change rowValue (A i) (fun j => sample j + Δ j) ≤ (rhs i : Rat)
    rw [rowValue_add]
    exact le_of_lt ((lt_sub_iff_add_lt'.mp ((upper.trans movement).trans_lt loose)))

end

end TFNP.LinearSystem
