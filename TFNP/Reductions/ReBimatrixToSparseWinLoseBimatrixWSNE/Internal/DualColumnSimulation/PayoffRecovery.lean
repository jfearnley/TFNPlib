import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ColumnRecovery

/-! # Active player payoff error after dual recovery -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

variable {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
variable {x : RowAction → Rat} {y : ColumnAction → Rat}

private theorem rowContribution_error
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    {i : Nat} (hi : i < rows) {p : Pair} (hp : p ∈ pairs rows columns a) :
    |rowContribution a y i p - (cutoff ε (y (.part p false)) * (a.entry i p.left).toRat +
      cutoff ε (y (.part p true)) * (a.entry i p.right).toRat)| ≤ 14 * ε := by
  have activeValue (side : Bool) : ReBimatrix.SmallPayoff (a.entry i (p.column side)) :=
    (shape _ (pair_column_lt hp side)).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have payoffBounds (side : Bool) : 0 ≤ (a.entry i (p.column side)).toRat ∧
      (a.entry i (p.column side)).toRat ≤ 2 := by
    rcases activeValue side with q0 | q1 | q2
    · simp [q0]
    · norm_num [q1]
    · rw [show a.entry i (p.column side) = two from q2, two_toRat]
      norm_num
  have loss (side : Bool) :
      let δ := (y (.part p side) - cutoff ε (y (.part p side))) * (a.entry i (p.column side)).toRat
      0 ≤ δ ∧ δ ≤ 6 * ε := by
    have w := eq.rightNonnegative _ (part_mem hp side)
    have d0 := sub_nonneg.mpr (cutoff_le ε _ w)
    have upper := le_cutoff_add ε (y (.part p side)) nonnegative
    obtain ⟨lo, hi⟩ := payoffBounds side
    refine ⟨mul_nonneg d0 lo, ?_⟩
    calc
      _ ≤ (3 * ε) * 2 := mul_le_mul (by linarith) hi lo (by positivity)
      _ = _ := by ring
  have originalDiff :
      |rowContribution a y i p - (y (.part p false) * (a.entry i p.left).toRat +
        y (.part p true) * (a.entry i p.right).toRat)| ≤ 2 * ε := by
    obtain ⟨row, left, right, _, twoLeft, twoRight⟩ := pairs_info hp
    by_cases same : i = p.row
    · subst i
      have balance := sum_column_balanced eq nonnegative alternative hp
      rw [rowContribution, ite_eq_left rfl, twoLeft, twoRight, two_toRat]
      have diff : two ≠ Rational.one := by decide
      rw [ite_eq_right diff, ite_eq_right diff, add_zero, add_zero]
      have factor : 2 * y (.sum p.row) - (y (.part p false) * 2 + y (.part p true) * 2) =
          2 * (y (.sum p.row) - (y (.part p false) + y (.part p true))) := by ring
      rw [factor, abs_mul, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 2)]
      exact mul_le_mul_of_nonneg_left balance (by norm_num)
    · have noTwo (side : Bool) : a.entry i (p.column side) ≠ two := by
        intro value
        have unique := two_row_unique (shape _ (pair_column_lt hp side)) row
          (show a.entry p.row (p.column side) = two by cases side <;> assumption) i hi
        exact same (unique.mp value)
      have term (side : Bool) :
          (if a.entry i (p.column side) = Rational.one then y (.part p side) else 0) =
            y (.part p side) * (a.entry i (p.column side)).toRat := by
        rcases activeValue side with q0 | q1 | q2
        · simp [q0, show Rational.zero ≠ Rational.one by decide]
        · simp [q1]
        · exact (noTwo side q2).elim
      rw [rowContribution, ite_eq_right same, zero_add]
      change |((if a.entry i (p.column false) = Rational.one then y (.part p false) else 0) +
        (if a.entry i (p.column true) = Rational.one then y (.part p true) else 0)) - _| ≤ _
      rw [term false, term true]
      simp [Pair.column, nonnegative]
  let lossL := (y (.part p false) - cutoff ε (y (.part p false))) * (a.entry i p.left).toRat
  let lossR := (y (.part p true) - cutoff ε (y (.part p true))) * (a.entry i p.right).toRat
  have lf : 0 ≤ lossL ∧ lossL ≤ 6 * ε := loss false
  have rt : 0 ≤ lossR ∧ lossR ≤ 6 * ε := loss true
  simp only [lossL, lossR, sub_mul] at lf rt
  obtain ⟨lower, upper⟩ := abs_le.mp originalDiff
  exact abs_le.mpr ⟨by linarith [lf.1, rt.1], by linarith [lf.2, rt.2]⟩

theorem original_rowPayoff_error
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    {i : Nat} (hi : i < rows) :
    |tablePayoff (columnsFor rows columns a) y (leftPayoff a (.original i)) -
      a.expected i columns (columnWeight (pairs rows columns a) ε y)| ≤
        14 * ((pairs rows columns a).length : Rat) * ε := by
  let selected := pairs rows columns a
  let untouched := untouchedColumns selected columns
  let copied := fun p : Pair => cutoff ε (y (.part p false)) * (a.entry i p.left).toRat +
    cutoff ε (y (.part p true)) * (a.entry i p.right).toRat
  have sourceEq : a.expected i columns (columnWeight selected ε y) = (selected.map copied).sum +
      (untouched.map fun j => y (.original j) * (a.entry i j).toRat).sum := by
    rw [PayoffMatrix.expected, sum_source_columns shape]
    congr 1 <;> congr 1
    · apply List.map_congr_left
      intro p hp
      have left := probabilityColumn_part shape hp false
      have right := probabilityColumn_part shape hp true
      change probabilityColumn selected p.left = _ at left
      change probabilityColumn selected p.right = _ at right
      simp [copied, columnWeight, left, right]
    · apply List.map_congr_left
      intro j hj
      have label := probabilityColumn_untouched hj
      change probabilityColumn selected j = _ at label
      simp only [columnWeight, label]
  change |tablePayoff (columnActions selected untouched) y (leftPayoff a (.original i)) -
    a.expected i columns (columnWeight selected ε y)| ≤ 14 * (selected.length : Rat) * ε
  rw [original_rowPayoff, sourceEq, add_sub_add_right_eq_sub]
  have bound (p : Pair) (hp : p ∈ selected) : |rowContribution a y i p - copied p| ≤ 14 * ε :=
    rowContribution_error shape eq nonnegative alternative hi hp
  have plus : (selected.map (rowContribution a y i)).sum ≤ (selected.map copied).sum +
      (selected.length : Rat) * (14 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
    exact List.sum_le_sum fun p hp => by
      dsimp [Function.const]
      linarith [(abs_le.mp (bound p hp)).2]
  have minus : (selected.map copied).sum ≤ (selected.map (rowContribution a y i)).sum +
      (selected.length : Rat) * (14 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
    exact List.sum_le_sum fun p hp => by
      dsimp [Function.const]
      linarith [(abs_le.mp (bound p hp)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
