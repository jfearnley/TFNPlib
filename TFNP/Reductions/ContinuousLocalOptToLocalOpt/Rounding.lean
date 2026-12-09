import TFNP.Problems.ContinuousLocalOpt.Grid

/-!
# Recovering continuous witnesses from a rounded local search

Give each grid point an integer cost by rounding down the potential in
units of half the requested error. At an integer local optimum, a failed
continuous optimum test gives a potential Lipschitz violation between the
update and the rounded update.

## References

Daskalakis and Papadimitriou, Theorems 2.1 and 2.3 of
[Continuous Local Search](https://people.csail.mit.edu/costis/CLS.pdf).
-/

namespace TFNP.ContinuousLocalOpt

def floorCost (step p : Rat) : Int := (p / step).floor

theorem potential_lt_add_step {a b step : Rat} (positive : 0 < step)
    (cost : floorCost step a ≤ floorCost step b) : a < b + step := by
  change (a / step).floor ≤ (b / step).floor at cost
  have floorLe : ((a / step).floor : Rat) ≤ ((b / step).floor : Rat) := by
    exact_mod_cast cost
  have aFloor := Rat.lt_floor_add_one (a / step)
  have bFloor := Rat.floor_le (b / step)
  simp only [Int.cast_add, Int.cast_one] at aFloor
  have scaled : a / step < b / step + 1 := by linarith
  calc
    a < (b / step + 1) * step := (div_lt_iff₀ positive).mp scaled
    _ = b + step := by rw [add_mul, div_mul_cancel₀ _ positive.ne', one_mul]

theorem rounded_cost_witness {m : Nat} (mPositive : 0 < m)
    (ε L : Rat) (epsilon : 0 < ε) (lip : 0 ≤ L)
    (mesh : 2 * L / (m : Rat) ≤ ε / 2)
    (px pq pfx distance : Rat) (close : distance ≤ 3 * (1 / (m : Rat))^2)
    (locallyOptimal : floorCost (ε/2) px ≤ floorCost (ε/2) pq) :
    px - ε ≤ pfx ∨ L^2 * distance < (pq - pfx)^2 := by
  by_cases h : px - ε ≤ pfx
  · exact Or.inl h
  · right
    have halfPos : 0 < ε / 2 := div_pos epsilon (by norm_num)
    have quantized := potential_lt_add_step halfPos locallyOptimal
    have gap : ε / 2 < pq - pfx := by linarith
    have gapSquared := pow_lt_pow_left₀ (n := 2) gap halfPos.le (by decide)
    have mRat : (0 : Rat) < m := by exact_mod_cast mPositive
    have meshNonneg : 0 ≤ 2 * L / (m : Rat) :=
      div_nonneg (mul_nonneg (by norm_num) lip) mRat.le
    have meshSquared := pow_le_pow_left₀ meshNonneg mesh 2
    have closeSquared := mul_le_mul_of_nonneg_left close (sq_nonneg L)
    have nonnegative : 0 ≤ L^2 * (1 / (m : Rat))^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [show (2 * L / (m : Rat))^2 = 4 * L^2 * (1 / (m : Rat))^2 by ring] at meshSquared
    nlinarith

theorem rounded_localOpt_witness {m : Nat} (mPositive : 0 < m)
    (ε L : Rat) (epsilon : 0 < ε) (lip : 0 ≤ L)
    (mesh : 2 * L / (m : Rat) ≤ ε / 2)
    (potential : Point → Rat) (update : Point → Point)
    (x q : Point)
    (close : squaredDistance q (update x) ≤ 3 * (1 / (m : Rat))^2)
    (locallyOptimal : floorCost (ε/2) (potential x) ≤ floorCost (ε/2) (potential q)) :
    potential x - ε ≤ potential (update x) ∨
      L^2 * squaredDistance q (update x) < (potential q - potential (update x))^2 :=
  rounded_cost_witness mPositive ε L epsilon lip mesh
    (potential x) (potential q) (potential (update x)) (squaredDistance q (update x)) close locallyOptimal

end TFNP.ContinuousLocalOpt
