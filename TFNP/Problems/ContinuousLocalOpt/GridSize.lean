import TFNP.Problems.ContinuousLocalOpt.Grid
import TFNP.Data.Circuit.RationalTrace.Precision

/-! # Encoding lengths of the finite-grid coordinates -/

namespace TFNP.ContinuousLocalOpt

theorem meshDenominator_le (ε L : Rat) (bits : Nat)
    (εDen : ε.den ≤ 2 ^ bits) (Lnum : L.num.natAbs ≤ 2 ^ bits) :
    meshDenominator ε L ≤ 2 ^ (bits + bits + 2) := by
  have p : 1 ≤ 2 ^ bits := Nat.one_le_pow _ _ (by decide)
  have product := Nat.mul_le_mul Lnum εDen
  calc
    meshDenominator ε L ≤ 1 + 2 * (2 ^ bits * 2 ^ bits) := by
      unfold meshDenominator
      rw [Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 product) 1
    _ ≤ 4 * (2 ^ bits * 2 ^ bits) := by
      have u := Nat.mul_le_mul p p
      simp only [Nat.one_mul] at u
      omega
    _ = _ := by rw [pow_add, pow_add]; ring

theorem gridPoint_fieldBounds {m : Nat} (positive : 0 < m) (k : Fin 3 → Fin (m + 1))
    (i : Fin 3) : (gridPoint m k i).den ≤ m ∧ (gridPoint m k i).num.natAbs ≤ m := by
  let q := gridPoint m k i
  have div : q = Rat.divInt (Int.ofNat (k i).val) (Int.ofNat m) := by
    rw [Rat.divInt_eq_div]
    change ((k i).val : Rat) / (m : Rat) = (((k i).val : Int) : Rat) / ((m : Int) : Rat)
    simp only [Int.cast_natCast]
  have denDvd : q.den ∣ m := by
    rw [div]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have lower := (gridPoint_inCube positive k i).1
  have upper := (gridPoint_inCube positive k i).2
  have dPos : (0 : Rat) < (q.den : Rat) := by exact_mod_cast q.den_pos
  have nLow : 0 ≤ q.num := Rat.num_nonneg.mpr lower
  have nHigh : (q.num : Rat) ≤ (q.den : Rat) := by
    have h : (q.num : Rat) / q.den ≤ 1 := by rw [q.num_div_den]; exact upper
    simpa only [one_mul] using (div_le_iff₀ dPos).mp h
  have nHighInt : q.num ≤ Int.ofNat q.den := by exact_mod_cast nHigh
  have nHighNat : q.num.natAbs ≤ q.den := by
    rw [← Int.ofNat_le, Int.natAbs_of_nonneg nLow]
    exact nHighInt
  have bound := Nat.le_of_dvd positive denDvd
  exact ⟨bound, nHighNat.trans bound⟩

theorem gridPoint_encodedLength {m bits : Nat} (positive : 0 < m) (bound : m ≤ 2 ^ bits)
    (k : Fin 3 → Fin (m + 1)) (i : Fin 3) :
    (Rational.mk (gridPoint m k i).num (gridPoint m k i).den).encodedLength ≤ 8 + 4 * bits := by
  obtain ⟨den, num⟩ := gridPoint_fieldBounds positive k i
  have widthDen := RationalCircuit.bitCount_pow_bound _ bits (den.trans bound)
  have widthNum := RationalCircuit.bitCount_pow_bound _ bits (num.trans bound)
  change 4 + 2 * Rational.bitCount (gridPoint m k i).num.natAbs +
    2 * Rational.bitCount (gridPoint m k i).den ≤ _
  omega

end TFNP.ContinuousLocalOpt
