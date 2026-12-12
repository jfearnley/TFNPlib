import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.InputConditions
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Recovery

/-!
# Recovery mass in a type-one equilibrium

For an n-by-n source game the row probability on the original actions
is at least 1/(48n). Before applying the cutoff, the column probability
on the two-copy blocks and untouched columns is at least 1/(24n).
The first copies of retained blocks together with the untouched
columns therefore carry at least 1/(192n).

These bounds use the payoff coverage property of the source matrices.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def originalRowMass (rows : List Unit) (x : RowAction → Rat) : Rat :=
  ((List.range rows.length).map (fun i => x (.original i))).sum

def availableColumnMass (selected untouched : List Nat) (y : ColumnAction → Rat) : Rat :=
  (selected.map (blockMass y)).sum + (untouched.map (fun j => y (.original j))).sum

def retainedColumnMass (selected untouched : List Nat) (ε : Rat) (y : ColumnAction → Rat) : Rat :=
  ((selected.filter (fun j => decide (11 * ε ≤ blockMass y j))).map (fun j => y (.first j))).sum +
    (untouched.map (fun j => y (.original j))).sum

private theorem encoded_column_upper {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (rows : List Unit) (size : rows.length = n)
    (selected : List Nat) (x : RowAction → Rat) (nonneg : ∀ r ∈ rowActions selected rows, 0 ≤ x r)
    {j : Nat} (hj : j < n) :
    let v := ((List.range rows.length).map fun i => x (.original i) * (b.entry j i).toRat).sum
    v ≤ 8 * originalRowMass rows x := by
  dsimp only
  change _ ≤ 8 * ((List.range rows.length).map (fun i => x (.original i))).sum
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro i hi
  have inside := List.mem_range.mp hi
  have bound := (source.passiveBounds j hj i (size ▸ inside)).2
  rw [mul_comm (8 : Rat)]
  exact mul_le_mul_of_nonneg_left bound (nonneg _ (originalRow_mem _ _ inside))

private theorem original_row_upper {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b)
    (y : ColumnAction → Rat)
    (nonneg : ∀ c ∈ columnActions ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2, 0 ≤ y c)
    {i : Nat} (hi : i < n) :
    let parts := (List.range n).partition (selectedColumn level a)
    tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a (.original i)) ≤
      4 * availableColumnMass parts.1 parts.2 y := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  rw [original_rowPayoff]
  have selected : (parts.1.map (fun j =>
      y (.first j) * (encodingPart level false (a.entry i j)).toRat +
        y (.second j) * (encodingPart level true (a.entry i j)).toRat)).sum ≤
      4 * (parts.1.map (blockMass y)).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro j hj
    obtain ⟨first, second, _⟩ := gadgetColumns_mem parts.1 parts.2 hj
    have h₀ := mul_le_mul_of_nonneg_left (encodingPart_bounds level false (a.entry i j)).2 (nonneg _ first)
    have h₁ := mul_le_mul_of_nonneg_left (encodingPart_bounds level true (a.entry i j)).2 (nonneg _ second)
    unfold blockMass
    linarith
  have untouched : (parts.2.map (fun j => y (.original j) * (a.entry i j).toRat)).sum ≤
      4 * (parts.2.map (fun j => y (.original j))).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro j hj
    have bound := (active_untouched_bounds source hi hj).2
    have nonnegative := nonneg _ (originalColumn_mem parts.1 _ hj)
    exact (mul_le_mul_of_nonneg_left bound nonnegative).trans (by linarith)
  unfold availableColumnMass
  linarith

theorem preCutoff_mass_bounds {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε < 1 / (48 * (n : Rat))) :
    let parts := (List.range n).partition (selectedColumn level a)
    1 / (48 * (n : Rat)) ≤ originalRowMass rows x ∧
      1 / (24 * (n : Rat)) ≤ availableColumnMass parts.1 parts.2 y := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  let τ := 1 / (48 * (n : Rat))
  have nRat : (0 : Rat) < n := by exact_mod_cast npos
  have τpos : 0 < τ := div_pos (by norm_num) (mul_pos (by norm_num) nRat)
  have floorEq : 1 / (3 * (n : Rat)) = 16 * τ := by
    unfold τ
    field_simp
    norm_num
  obtain ⟨⟨bestA, memA, floorA⟩, ⟨bestB, memB, floorB⟩⟩ := response_floors source npos rows size eq
  rw [floorEq] at floorA floorB
  have alternative : ∃ c ∈ cs, ε < tablePayoff rs x (rightPayoff b c) :=
    ⟨bestB, memB, by linarith⟩
  have unique : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have rowLower : τ ≤ originalRowMass rows x := by
    by_contra! low
    have exclude (c : ColumnAction) (hc : c ∈ cs)
        (bound : tablePayoff rs x (rightPayoff b c) ≤ 8 * originalRowMass rows x) :
        y c = 0 := by
      apply le_antisymm _ (eq.rightNonnegative c hc)
      by_contra! positive
      have gap := eq.rightDeviation c hc bestB memB positive
      linarith
    have triggers (j : Nat) (hj : j ∈ parts.1) : y (.trigger j) = 0 := by
      have upper := encoded_column_upper source rows size parts.1 x eq.leftNonnegative (partition_selected.mp hj).1
      exact exclude _ (gadgetColumns_mem parts.1 parts.2 hj).2.2
        ((encoded_columnPayoff b parts.1 rows x j).1.trans_le upper)
    have untouched (j : Nat) (hj : j ∈ parts.2) : y (.original j) = 0 := by
      have upper := encoded_column_upper source rows size parts.1 x eq.leftNonnegative (partition_untouched.mp hj).1
      exact exclude _ (originalColumn_mem parts.1 parts.2 hj)
        ((encoded_columnPayoff b parts.1 rows x j).2.trans_le upper)
    have triggerSum : (parts.1.map (fun j => y (.trigger j))).sum = 0 := by
      apply List.sum_eq_zero
      rintro _ h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact triggers j hj
    have untouchedSum : (parts.2.map (fun j => y (.original j))).sum = 0 := by
      apply List.sum_eq_zero
      rintro _ h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact untouched j hj
    have total := eq.rightSum
    change (cs.map y).sum = 1 at total
    rw [show cs = columnActions parts.1 parts.2 from rfl, columnAction_mass, triggerSum, untouchedSum,
      add_zero, add_zero] at total
    have nonneg (j : Nat) (hj : j ∈ parts.1) : 0 ≤ blockMass y j := by
      obtain ⟨first, second, _⟩ := gadgetColumns_mem parts.1 parts.2 hj
      exact add_nonneg (eq.rightNonnegative _ first) (eq.rightNonnegative _ second)
    have count : parts.1.length ≤ n := by
      have h := partition_length (List.range n) (selectedColumn level a)
      rw [List.length_range] at h
      change parts.1.length + parts.2.length = n at h
      omega
    obtain ⟨j, hj, heavy⟩ := exists_heavy_action parts.1 (blockMass y) n npos count total nonneg
    have unitEq : 1 / (n : Rat) = 48 * τ := by unfold τ; field_simp
    rw [unitEq] at heavy
    have witness := encoded_large_witness source rows size y eq.rightNonnegative hj
    have play := surviving_block_plays_trigger eq nonnegative alternative unique hj
      (by linarith) (by linarith) witness
    rw [triggers j hj] at play
    exact (lt_irrefl _ play)
  refine ⟨rowLower, ?_⟩
  have pairEq : 1 / (24 * (n : Rat)) = 2 * τ := by unfold τ; field_simp; norm_num
  rw [pairEq]
  by_contra! low
  have noOriginal (i : Nat) (hi : i < n) : x (.original i) = 0 := by
    have belongs := originalRow_mem parts.1 rows (size.symm ▸ hi)
    apply le_antisymm _ (eq.leftNonnegative _ belongs)
    by_contra! positive
    have gap := eq.leftDeviation _ belongs bestA memA positive
    have cap := original_row_upper source y eq.rightNonnegative hi
    linarith
  have zero : originalRowMass rows x = 0 := by
    unfold originalRowMass
    apply List.sum_eq_zero
    rintro _ h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact noOriginal i (size ▸ List.mem_range.mp hi)
  rw [zero] at rowLower
  linarith

theorem recovery_mass_bounds {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε ≤ 1 / (528 * (n : Rat)^2)) :
    let parts := (List.range n).partition (selectedColumn level a)
    1 / (48 * (n : Rat)) ≤ originalRowMass rows x ∧
      1 / (192 * (n : Rat)) ≤ retainedColumnMass parts.1 parts.2 ε y := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  have nRat : (1 : Rat) ≤ n := by exact_mod_cast npos
  have τpos : (0 : Rat) < 48 * (n : Rat) := by positivity
  have stronger : ε < 1 / (48 * (n : Rat)) := by
    apply small.trans_lt
    apply (div_lt_div_iff_of_pos_left (by norm_num) (by positivity) τpos).mpr
    nlinarith
  obtain ⟨row, available⟩ := preCutoff_mass_bounds source npos rows size eq nonnegative stronger
  refine ⟨row, ?_⟩
  let keep := fun j : Nat => decide (11 * ε ≤ blockMass y j)
  let free := (parts.2.map (fun j => y (.original j))).sum
  have unique : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have count : parts.1.length ≤ n := by
    simp only [parts, List.partition_eq_filter_filter]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have retained := retainedBlockMass_lower_bound n ε free (parts.1.map (blockMass y))
    npos nonnegative (by simpa only [List.length_map] using count) small available
  rw [List.filter_map] at retained
  change 1 / (48 * (n : Rat)) ≤ ((parts.1.filter keep).map (blockMass y)).sum + free at retained
  obtain ⟨_, best⟩ := response_floors source npos rows size eq
  obtain ⟨j, hj, floor⟩ := best
  have alternative : ∃ c ∈ columnActions parts.1 parts.2,
      ε < tablePayoff (rowActions parts.1 rows) x (rightPayoff b c) := by
    refine ⟨j, hj, stronger.trans_le ?_⟩
    have enlarge : 1 / (48 * (n : Rat)) ≤ 1 / (3 * (n : Rat)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    exact enlarge.trans floor
  have firsts : (1 / 4 : Rat) * ((parts.1.filter keep).map (blockMass y)).sum ≤
      ((parts.1.filter keep).map (fun j => y (.first j))).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro k hk
    have ⟨member, kept⟩ := List.mem_filter.mp hk
    have balanced := gadget_columns_balanced eq nonnegative alternative unique member
    have q := retained_first_mass balanced (of_decide_eq_true kept) nonnegative
    linarith
  have freeNonneg : 0 ≤ free := by
    apply List.sum_nonneg
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    exact eq.rightNonnegative _ (originalColumn_mem parts.1 parts.2 hk)
  have scale : 1 / (192 * (n : Rat)) = (1 / 4 : Rat) * (1 / (48 * (n : Rat))) := by
    field_simp
    norm_num
  change 1 / (192 * (n : Rat)) ≤ ((parts.1.filter keep).map (fun j => y (.first j))).sum + free
  rw [scale]
  linarith

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
