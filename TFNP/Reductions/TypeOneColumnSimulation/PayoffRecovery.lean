import TFNP.Reductions.TypeOneColumnSimulation.RecoveredMass

/-!
# Payoff comparison before normalization

On retained columns the imbalance of the gadget copies controls the
difference in payoff. Discarding a column costs at most its mass times
the cap on encoded payoffs. Summing gives a bound for every original
row, including rows outside the support.
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix
open scoped BigOperators

def columnWeight (selected : List Nat) (ε : Rat) (y : ColumnAction → Rat) (j : Nat) : Rat :=
  if j ∈ selected then
    if 11 * ε ≤ blockMass y j then y (.first j) else 0
  else y (.original j)

theorem original_rowPayoff_error {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε < 1 / (3 * (n : Rat))) {i : Nat} (hi : i < n) :
    let parts := (List.range n).partition (selectedColumn level a)
    |tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a (.original i)) -
      ((List.range n).map (fun j => columnWeight parts.1 ε y j * (a.entry i j).toRat)).sum| ≤
      44 * (n : Rat) * ε := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  let contribution := fun j =>
    y (.first j) * (encodingPart level false (a.entry i j)).toRat +
      y (.second j) * (encodingPart level true (a.entry i j)).toRat
  let original := fun j => columnWeight parts.1 ε y j * (a.entry i j).toRat
  have nodup : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  obtain ⟨_, j, hj, response⟩ := response_floors source npos rows size eq
  have alternative : ∃ c ∈ columnActions parts.1 parts.2, ε <
      tablePayoff (rowActions parts.1 rows) x (rightPayoff b c) := ⟨j, hj, small.trans_le response⟩
  have term (j : Nat) (hj : j ∈ parts.1) : |contribution j - original j| ≤ 44 * ε := by
    have ⟨first, second, _⟩ := gadgetColumns_mem parts.1 parts.2 hj
    have y0 := eq.rightNonnegative _ first
    have y1 := eq.rightNonnegative _ second
    by_cases kept : 11 * ε ≤ blockMass y j
    · have balanced := gadget_columns_balanced eq nonnegative alternative nodup hj
      have err := encodingPart_error level (a.entry i j) (y (.first j)) (y (.second j))
        (source.activeValues i hi j (partition_selected.mp hj).1)
      have half : 0 ≤ level.half.toRat ∧ level.half.toRat ≤ 4 := by
        cases level <;> norm_num [Level.half, BimatrixStageOne.two, BimatrixStageOne.four, Rational.toRat_eq_div]
      simp only [original, columnWeight, ite_eq_left hj, ite_eq_left kept]
      exact err.trans ((mul_le_mul half.2 balanced (abs_nonneg _) (by norm_num : (0 : Rat) ≤ 4)).trans (by linarith))
    · have p0 := encodingPart_bounds level false (a.entry i j)
      have p1 := encodingPart_bounds level true (a.entry i j)
      have above : 0 ≤ contribution j := add_nonneg (mul_nonneg y0 p0.1) (mul_nonneg y1 p1.1)
      have h0 := mul_le_mul_of_nonneg_left p0.2 y0
      have h1 := mul_le_mul_of_nonneg_left p1.2 y1
      have low := lt_of_not_ge kept
      unfold blockMass at low
      simp only [original, columnWeight, ite_eq_left hj, ite_eq_right kept, zero_mul, sub_zero, abs_of_nonneg above]
      dsimp only [contribution]
      linarith
  have sumEq := ((partition_perm (List.range n) (selectedColumn level a)).map original).sum_eq
  rw [List.map_append, List.sum_append] at sumEq
  have freeEq : (parts.2.map original).sum = (parts.2.map (fun k => y (.original k) * (a.entry i k).toRat)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have absent : k ∉ parts.1 := fun h => Bool.noConfusion
      ((partition_selected.mp h).2.symm.trans (partition_untouched.mp hk).2)
    simp only [original, columnWeight, ite_eq_right absent]
  change |tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a (.original i)) -
    ((List.range n).map original).sum| ≤ _
  rw [original_rowPayoff, ← sumEq, freeEq, add_sub_add_right_eq_sub]
  change |(parts.1.map contribution).sum - (parts.1.map original).sum| ≤ _
  rw [← List.sum_toFinset _ nodup, ← List.sum_toFinset _ nodup, ← Finset.sum_sub_distrib]
  have count : (parts.1.toFinset.card : Rat) ≤ n := by
    rw [List.toFinset_card_of_nodup nodup]
    exact_mod_cast (show parts.1.length ≤ n by
      simp only [parts, List.partition_eq_filter_filter]
      exact (List.length_filter_le _ _).trans_eq List.length_range)
  calc
    _ ≤ ∑ k ∈ parts.1.toFinset, |contribution k - original k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ parts.1.toFinset, 44 * ε :=
      Finset.sum_le_sum fun k hk => term k (List.mem_toFinset.mp hk)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right count (show 0 ≤ 44 * ε by positivity)]

end TFNP.TypeOneColumnSimulation
