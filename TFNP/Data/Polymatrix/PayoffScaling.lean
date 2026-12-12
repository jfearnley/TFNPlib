import TFNP.Data.Polymatrix.BimatrixTable

/-! # Scaling expected payoffs after conditioning a strategy -/

namespace TFNP.Polymatrix

theorem scaled_gap {gap mass scale err : Rat} (scalePos : 0 < scale)
    (lower : 1 / scale ≤ mass) (errNonneg : 0 ≤ err) (estimate : mass * gap ≤ err) :
    gap ≤ scale * err := by
  have massPos := (div_pos (by norm_num : (0 : Rat) < 1) scalePos).trans_le lower
  apply (mul_le_mul_iff_right₀ massPos).mp
  calc
    mass * gap ≤ err := estimate
    _ = (1 / scale) * (scale * err) := by field_simp
    _ ≤ mass * (scale * err) := mul_le_mul_of_nonneg_right lower (mul_nonneg scalePos.le errNonneg)

theorem expected_mul_mass (m : PayoffMatrix) (i n : Nat) (p w : Nat → Rat) (mass : Rat)
    (scale : ∀ j < n, mass * p j = w j) :
    mass * m.expected i n p = m.expected i n w := by
  rw [PayoffMatrix.expected, PayoffMatrix.expected, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [← mul_assoc, scale j (List.mem_range.mp hj)]

end TFNP.Polymatrix
