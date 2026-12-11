import TFNP.Problems.SparseWinLoseBimatrixWSNE

/-! # Comparing the bimatrix witness budgets -/

namespace TFNP.SparseWinLoseBimatrixWSNE

open Polymatrix

/-- The budget for reallocated profiles includes the ordinary Nash budget. -/
theorem nashWitnessLimit_le (g : Game) :
    BimatrixNash.witnessLimit g ≤ SparseWinLoseBimatrixWSNE.witnessLimit g := by
  unfold SparseWinLoseBimatrixWSNE.witnessLimit
  let n := g.encodedSize + 1
  have positive : 0 < n := Nat.zero_lt_succ _
  let size := BimatrixNash.witnessLimit g
  have inner : size ≤ 11 + 4 * (size * n) :=
    (Nat.le_mul_of_pos_right size positive).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_add_left ..))
  calc
    size ≤ n * (11 + 4 * (size * n)) := inner.trans (Nat.le_mul_of_pos_left _ positive)
    _ ≤ 4 + n * (11 + 4 * (size * n)) := Nat.le_add_left ..
    _ ≤ n * (4 + n * (11 + 4 * (size * n))) := Nat.le_mul_of_pos_left _ positive
    _ ≤ 1 + _ := Nat.le_add_left ..

end TFNP.SparseWinLoseBimatrixWSNE
