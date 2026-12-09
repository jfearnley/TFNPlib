import TFNP.Problems.NDStrongTucker

/-!
# Rounding replicated sign samples to ND-StrongTucker coordinates

The number of positions per row is seven times the least odd number at
least the grid dimension. The odd count avoids midpoint ties under
sign reversal. Changing at most as many bits as there are grid dimensions
can move the rounded coordinate by at most one.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Section 5.1 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP.NDStrongTucker

def rowResolution (dimensions : Nat) : Nat := dimensions + (1 - dimensions % 2)

def roundCount (resolution ones : Nat) : Nat := (resolution + 2 * ones) / (2 * resolution)

def roundRow (dimensions : Nat) (row : Bits) : Nat := roundCount (rowResolution dimensions) (row.count true)

def disagreements (left right : Bits) : Nat := ((left.zip right).filter fun (a, b) => a != b).length

theorem rowResolution_ge (dimensions : Nat) : dimensions ≤ rowResolution dimensions := Nat.le_add_right ..

theorem rowResolution_odd (dimensions : Nat) : rowResolution dimensions % 2 = 1 := by
  unfold rowResolution
  omega

theorem rowResolution_pos (dimensions : Nat) : 0 < rowResolution dimensions := by
  have odd := rowResolution_odd dimensions
  omega

theorem roundCount_le_seven {r k : Nat} (positive : 0 < r) (fits : k ≤ 7 * r) : roundCount r k ≤ 7 := by
  apply Nat.le_of_lt_succ
  rw [roundCount, Nat.div_lt_iff_lt_mul (by omega)]
  omega

theorem roundCount_near {r k l : Nat} (positive : 0 < r) (close : k ≤ l + r) :
    roundCount r k ≤ roundCount r l + 1 := by
  have bound : r + 2 * k ≤ (r + 2 * l) + 2 * r := by omega
  have divided := Nat.div_le_div_right (c := 2 * r) bound
  simpa [roundCount, Nat.add_div_right _ (show 0 < 2 * r by omega)] using divided

theorem roundCount_reflect {r k : Nat} (odd : r % 2 = 1) (fits : k ≤ 7 * r) :
    roundCount r (7 * r - k) + roundCount r k = 7 := by
  let d := 2 * r
  let m := (r + 2 * k) % d
  have positive : 0 < r := by omega
  have denominator : 0 < d := by change 0 < 2 * r; omega
  have decompose : m + d * roundCount r k = r + 2 * k := Nat.mod_add_div _ _
  have mBound : m < d := Nat.mod_lt _ denominator
  have nonzero : 0 < m := by
    have oddSum : m + 2 * (r * roundCount r k) = r + 2 * k := by simpa [d, Nat.mul_assoc] using decompose
    omega
  have qBound := roundCount_le_seven positive fits
  have mulLow := Nat.mul_le_mul_left d qBound
  have all : d * 7 = 14 * r := by dsimp [d]; omega
  have split : r + 2 * (7 * r - k) = (d - m) + d * (7 - roundCount r k) := by
    rw [Nat.mul_sub_left_distrib d 7, all]
    rw [all] at mulLow
    change m + (2 * r) * roundCount r k = r + 2 * k at decompose
    change (2 * r) * roundCount r k ≤ 14 * r at mulLow
    change _ = (2 * r - m) + (14 * r - (2 * r) * roundCount r k)
    omega
  have divided : (r + 2 * (7 * r - k)) / d = 7 - roundCount r k := by
    rw [split, Nat.add_mul_div_left _ _ denominator, Nat.div_eq_of_lt (show d - m < d by omega), Nat.zero_add]
  change (r + 2 * (7 * r - k)) / d + roundCount r k = 7
  omega

private theorem count_le_count_add_disagreements {left right : Bits} (size : left.length = right.length) :
    left.count true ≤ right.count true + disagreements left right := by
  induction left generalizing right with
  | nil => simp
  | cons a left ih =>
    cases right with
    | nil => simp at size
    | cons b right =>
      have tail := ih (Nat.succ.inj size)
      cases a <;> cases b <;> simp [disagreements] at * <;> omega

private theorem count_flip (row : Bits) : (row.map Bool.not).count true + row.count true = row.length := by
  induction row with
  | nil => decide
  | cons a row ih => cases a <;> simp at * <;> omega

theorem roundRow_near {dimensions : Nat} {left right : Bits} (size : left.length = right.length)
    (close : disagreements left right ≤ dimensions) : roundRow dimensions left ≤ roundRow dimensions right + 1 := by
  have bound := count_le_count_add_disagreements size
  have resolution := rowResolution_ge dimensions
  exact roundCount_near (rowResolution_pos dimensions) (by omega)

theorem roundRow_reflect {dimensions : Nat} {row : Bits} (size : row.length = 7 * rowResolution dimensions) :
    roundRow dimensions (row.map Bool.not) + roundRow dimensions row = 7 := by
  have count := count_flip row
  rw [size] at count
  have other : (row.map Bool.not).count true = 7 * rowResolution dimensions - row.count true := by omega
  unfold roundRow
  rw [other]
  exact roundCount_reflect (rowResolution_odd dimensions) (by omega)

end TFNP.NDStrongTucker
