import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Payoffs

/-!
# Positive mass for both recovered strategies

The original row block and the selected copy columns each retain
inverse-polynomial mass. This gives well-defined normalization and a
quadratic bound on the increase of the equilibrium tolerance.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix E, Lemmas 24–27 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A5).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open DualColumnSimulation (SourcePayoffs)

variable {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
variable {x : RowAction → Rat} {y : ColumnAction → Rat}

private theorem rowPayoff_upper (source : SourcePayoffs rows columns a b) (eq : Equilibrium rows columns a b ε x y)
    {i : Nat} (hi : i < rows) :
    tablePayoff (columnsFor columns a) y (leftPayoff a (.original i)) ≤
      2 * coreColumnMass (columnPartition columns a).1 (columnPartition columns a).2 y := by
  rw [columnsFor, original_rowPayoff, coreColumnMass, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply add_le_add
  · apply List.sum_le_sum
    intro j hj
    have term (s : Slot) : y (.copy j s) * (encodingPart a i j s).toRat ≤ 2 * y (.copy j s) := by
      have mem : ColumnAction.copy j s ∈ columnsFor columns a := (columnAction_mem_iff _ _ _).mpr hj
      have prob := eq.rightNonnegative _ mem
      rcases encoded_unit a i j s with zero | one
      · simpa [zero] using mul_nonneg (by norm_num : (0 : Rat) ≤ 2) prob
      · simp only [one, Rational.toRat_one, mul_one]
        linarith
    unfold rowCopyValue copyMass
    linarith only [term .first, term .second, term .third]
  · apply List.sum_le_sum
    intro j hj
    have mem : ColumnAction.original j ∈ columnsFor columns a := (columnAction_mem_iff _ _ _).mpr hj
    have bound := (source.activeBounds i hi j (mem_untouched.mp hj).1).2
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left bound (eq.rightNonnegative _ mem)

private theorem columnPayoff_upper (source : SourcePayoffs rows columns a b) (eq : Equilibrium rows columns a b ε x y)
    {j : Nat} (hj : j < columns) :
    b.expected j rows (fun i => x (.original i)) ≤ 2 * originalRowMass rows x := by
  rw [PayoffMatrix.expected, originalRowMass, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro i hi
  have inside := List.mem_range.mp hi
  have mem : RowAction.original i ∈ rowsFor rows columns a := (rowAction_mem_iff _ _ _).mpr inside
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (source.passiveBounds j hj i inside).2 (eq.leftNonnegative _ mem)

private theorem core_le_uncut (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c)) :
    let parts := columnPartition columns a
    coreColumnMass parts.1 parts.2 y ≤ 3 * uncutColumnMass parts.1 parts.2 y + (parts.1.length : Rat) * (2 * ε) := by
  dsimp only
  let parts := columnPartition columns a
  have copies : (parts.1.map (copyMass y)).sum ≤
      3 * (parts.1.map (fun j => y (.copy j .first))).sum + (parts.1.length : Rat) * (2 * ε) := by
    rw [← List.sum_map_mul_left, ← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
    apply List.sum_le_sum
    intro j hj
    unfold copyMass
    dsimp [Function.const]
    have balance := copies_balanced eq nonnegative alternative (selected_nodup columns a) hj .first
    linarith only [balance .second, balance .third]
  have plain : 0 ≤ (parts.2.map fun j => y (.original j)).sum := List.sum_nonneg (by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact eq.rightNonnegative _ ((columnAction_mem_iff _ _ _).mpr hj))
  change coreColumnMass parts.1 parts.2 y ≤ 3 * uncutColumnMass parts.1 parts.2 y + (parts.1.length : Rat) * (2 * ε)
  unfold coreColumnMass uncutColumnMass
  linarith only [copies, plain]

private theorem rowMass_lower (length : a.length = rows) (source : SourcePayoffs rows columns a b)
    (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε) {s : Rat}
    (rightFloor : ∃ j ∈ columnsFor columns a, 512 * s ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (epsSmall : ε < s) (lostSmall : ((columnPartition columns a).1.length : Rat) * ε < s)
    (unit : 98 * s < 1) : 32 * s ≤ originalRowMass rows x := by
  let parts := columnPartition columns a
  obtain ⟨j, hj, value⟩ := rightFloor
  have alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c) :=
    ⟨j, hj, by linarith⟩
  by_contra! small
  have exclude {c : ColumnAction} (hc : c ∈ columnsFor columns a)
      (upper : tablePayoff (rowsFor rows columns a) x (rightPayoff b c) ≤ 2 * originalRowMass rows x) : y c = 0 := by
    apply le_antisymm _ (eq.rightNonnegative _ hc)
    by_contra! positive
    have dev := eq.rightDeviation _ hc j hj positive
    linarith
  have trigger (c : Nat) (hc : c ∈ parts.1) : y (.trigger c) = 0 := by
    apply exclude ((columnAction_mem_iff _ _ _).mpr hc)
    rw [(encoded_columnPayoff b parts.1 rows x c).1]
    exact columnPayoff_upper source eq (mem_selected.mp hc).1
  have untouched (c : Nat) (hc : c ∈ parts.2) : y (.original c) = 0 := by
    apply exclude ((columnAction_mem_iff _ _ _).mpr hc)
    rw [(encoded_columnPayoff b parts.1 rows x c).2]
    exact columnPayoff_upper source eq (mem_untouched.mp hc).1
  have copySmall (c : Nat) (hc : c ∈ parts.1) : copyMass y c ≤ 18 * ε := by
    by_contra! kept
    have positive : 0 < copyMass y c := by linarith
    have plays := retained_block_plays_trigger eq nonnegative alternative (selected_nodup _ _) hc positive
      kept.le (selected_witness length source hc eq.rightNonnegative)
    rw [trigger c hc] at plays
    exact (lt_irrefl 0) plays
  have mass := eq.rightSum
  change ((columnActions parts.1 parts.2).map y).sum = 1 at mass
  rw [columnMass_eq, List.sum_eq_zero (l := parts.1.map fun j => y (.trigger j)) (fun q hq => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact trigger c hc), add_zero, coreColumnMass,
    List.sum_eq_zero (l := parts.2.map fun j => y (.original j)) (fun q hq => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      exact untouched c hc), add_zero] at mass
  have lim : (parts.1.map (copyMass y)).sum ≤ (parts.1.length : Rat) * (18 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const]
    exact List.sum_le_sum copySmall
  rw [mul_comm 18, ← mul_assoc] at lim
  change (parts.1.length : Rat) * ε < s at lostSmall
  linarith

private theorem uncut_lower (source : SourcePayoffs rows columns a b) (eq : Equilibrium rows columns a b ε x y)
    (nonnegative : 0 ≤ ε) {s : Rat}
    (leftFloor : ∃ i ∈ rowsFor rows columns a, 512 * s ≤ tablePayoff (columnsFor columns a) y (leftPayoff a i))
    (rightFloor : ∃ j ∈ columnsFor columns a, 512 * s ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (epsSmall : ε < s) (lostSmall : ((columnPartition columns a).1.length : Rat) * ε < s)
    (unit : 98 * s < 1) :
    let parts := columnPartition columns a
    32 * s ≤ uncutColumnMass parts.1 parts.2 y := by
  dsimp only
  let parts := columnPartition columns a
  obtain ⟨i, hi, value⟩ := leftFloor
  obtain ⟨j, hj, right⟩ := rightFloor
  have alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c) :=
    ⟨j, hj, by linarith⟩
  by_contra! tooSmall
  have lim := core_le_uncut eq nonnegative alternative
  change coreColumnMass parts.1 parts.2 y ≤ 3 * uncutColumnMass parts.1 parts.2 y + (parts.1.length : Rat) * (2 * ε) at lim
  change uncutColumnMass parts.1 parts.2 y < 32 * s at tooSmall
  change (parts.1.length : Rat) * ε < s at lostSmall
  rw [mul_comm 2, ← mul_assoc] at lim
  have core : coreColumnMass parts.1 parts.2 y < 98 * s := by linarith
  have rowZero (r : Nat) (hr : r < rows) : x (.original r) = 0 := by
    have mem : RowAction.original r ∈ rowsFor rows columns a := (rowAction_mem_iff _ _ _).mpr hr
    apply le_antisymm _ (eq.leftNonnegative _ mem)
    by_contra! plays
    have dev := eq.leftDeviation _ mem i hi plays
    have upper := rowPayoff_upper source eq hr
    change _ ≤ 2 * coreColumnMass parts.1 parts.2 y at upper
    linarith
  have noValue (c : Nat) : b.expected c rows (fun r => x (.original r)) = 0 := by
    unfold PayoffMatrix.expected
    apply List.sum_eq_zero
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    dsimp only
    rw [rowZero r (List.mem_range.mp hr), zero_mul]
  have trigger (c : Nat) (hc : c ∈ parts.1) : y (.trigger c) = 0 :=
    column_zero_of_payoff_zero eq alternative ((columnAction_mem_iff _ _ _).mpr hc)
      ((encoded_columnPayoff b parts.1 rows x c).1.trans (noValue c))
  have mass := eq.rightSum
  change ((columnActions parts.1 parts.2).map y).sum = 1 at mass
  rw [columnMass_eq, List.sum_eq_zero (l := parts.1.map fun j => y (.trigger j)) (fun q hq => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact trigger c hc), add_zero] at mass
  linarith

theorem cutoff_loss (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c))
    {j : Nat} (hj : j ∈ (columnPartition columns a).1) :
    0 ≤ y (.copy j .first) - cutoff ε y j ∧ y (.copy j .first) - cutoff ε y j ≤ 7 * ε := by
  have mem : ColumnAction.copy j .first ∈ columnsFor columns a := (columnAction_mem_iff _ _ _).mpr hj
  unfold cutoff
  split
  · simp [nonnegative]
  · rename_i small
    have balance := copies_balanced eq nonnegative alternative (selected_nodup columns a) hj
    rw [sub_zero]
    refine ⟨eq.rightNonnegative _ mem, ?_⟩
    unfold copyMass at small
    linarith only [small, nonnegative, balance .second .first, balance .third .first]

theorem recovery_mass_bounds (length : a.length = rows) (source : SourcePayoffs rows columns a b)
    (npos : 0 < max rows columns) (eq : Equilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (small : 2048 * ((max rows columns : Nat) : Rat)^2 * ε < 1) :
    let parts := columnPartition columns a
    1 / (64 * ((max rows columns : Nat) : Rat)) ≤ originalRowMass rows x ∧
      1 / (128 * ((max rows columns : Nat) : Rat)) ≤ retainedColumnMass parts.1 parts.2 y ε := by
  dsimp only
  let n := max rows columns
  let s : Rat := 1 / (2048 * (n : Rat))
  let parts := columnPartition columns a
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast npos
  have nRat : (0 : Rat) < n := by positivity
  have den : (0 : Rat) < 2048 * (n : Rat) := by positivity
  have scaled : (n : Rat) * ε < s := (lt_div_iff₀ den).mpr (by nlinarith only [small])
  have unscaled : ε ≤ (n : Rat) * ε := by simpa using mul_le_mul_of_nonneg_right nOne nonnegative
  have epsSmall : ε < s := unscaled.trans_lt scaled
  have count : parts.1.length ≤ n := by
    have upper := List.length_filter_le (p := selectedColumn a) (l := List.range columns)
    rw [List.length_range] at upper
    simp only [parts, List.partition_eq_filter_filter]
    exact upper.trans (le_max_right ..)
  have lostSmall : (parts.1.length : Rat) * ε < s :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) nonnegative).trans_lt scaled
  have scaleSmall : s ≤ 1 / 2048 := (div_le_iff₀ den).mpr (by linarith)
  have unit : 98 * s < 1 := by linarith
  have response : 512 * s = 1 / (4 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have rowFloor : 32 * s = 1 / (64 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have colFloor : 16 * s = 1 / (128 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have bounds := response_floors source npos eq
  rw [← response] at bounds
  have row := rowMass_lower length source eq nonnegative bounds.2 epsSmall lostSmall unit
  have available := uncut_lower source eq nonnegative bounds.1 bounds.2 epsSmall lostSmall unit
  have alternative : ∃ c ∈ columnsFor columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c) := by
    obtain ⟨c, hc, payoff⟩ := bounds.2
    exact ⟨c, hc, by linarith⟩
  have cutoffLoss : uncutColumnMass parts.1 parts.2 y ≤ retainedColumnMass parts.1 parts.2 y ε +
      (parts.1.length : Rat) * (7 * ε) := by
    rw [uncutColumnMass, retainedColumnMass, add_right_comm, ← nsmul_eq_mul, ← List.sum_replicate,
      ← List.map_const, ← List.sum_map_add]
    apply add_le_add_left
    apply List.sum_le_sum
    intro j hj
    dsimp [Function.const]
    linarith only [(cutoff_loss eq nonnegative alternative hj).2]
  rw [mul_comm 7, ← mul_assoc] at cutoffLoss
  rw [← rowFloor, ← colFloor]
  change 32 * s ≤ originalRowMass rows x ∧ 16 * s ≤ retainedColumnMass parts.1 parts.2 y ε
  change 32 * s ≤ uncutColumnMass parts.1 parts.2 y at available
  exact ⟨row, by linarith⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
