import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ResponseBounds

/-!
# Mass retained by dual simulation recovery

The row strategy keeps the original rows. The column strategy keeps the
untouched columns and the part columns above the cutoff. Both retained
strategies have inverse-polynomial mass, so their renormalizations are
well-defined.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix F, Lemmas 33–35 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A6).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix

def originalRowMass (rows : Nat) (x : RowAction → Rat) : Rat :=
  ((List.range rows).map fun i => x (.original i)).sum

def cutoff (ε w : Rat) : Rat := if 3 * ε ≤ w then w else 0

def availableColumnMass (selected : List Pair) (untouched : List Nat) (y : ColumnAction → Rat) : Rat :=
  (selected.map (fun p => y (.part p false) + y (.part p true))).sum +
    (untouched.map fun j => y (.original j)).sum

def retainedColumnMass (selected : List Pair) (untouched : List Nat) (y : ColumnAction → Rat) (ε : Rat) : Rat :=
  (selected.map (fun p => cutoff ε (y (.part p false)) + cutoff ε (y (.part p true)))).sum +
    (untouched.map fun j => y (.original j)).sum

private def activeColumnMass (selected : List Pair) (untouched : List Nat) (y : ColumnAction → Rat) : Rat :=
  (selected.map (fun p => y (.sum p.row) + y (.part p false) + y (.part p true))).sum +
    (untouched.map fun j => y (.original j)).sum

private theorem columnMass_eq (selected : List Pair) (untouched : List Nat) (y : ColumnAction → Rat) :
    ((columnActions selected untouched).map y).sum = activeColumnMass selected untouched y +
      (selected.map (fun p => y (.trigger p false) + y (.trigger p true))).sum := by
  simp [columnActions, activeColumnMass, List.map_map, Function.comp_def, List.sum_append,
    sum_map_blocks, ← List.sum_map_add, add_assoc, add_comm, add_left_comm]

theorem cutoff_le (ε w : Rat) (nonnegative : 0 ≤ w) : cutoff ε w ≤ w := by
  unfold cutoff
  split <;> first | exact le_refl _ | exact nonnegative

theorem le_cutoff_add (ε w : Rat) (nonnegative : 0 ≤ ε) : w ≤ cutoff ε w + 3 * ε := by
  unfold cutoff
  split <;> linarith

variable {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
variable {x : RowAction → Rat} {y : ColumnAction → Rat}

private theorem columnPayoff_upper (source : SourcePayoffs rows columns a b)
    (eq : SimulationEquilibrium rows columns a b ε x y) {j : Nat} (hj : j < columns) :
    ((List.range rows).map (fun i => x (.original i) * (b.entry j i).toRat)).sum ≤ 2 * originalRowMass rows x := by
  rw [originalRowMass, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro i hi
  have iLt := List.mem_range.mp hi
  have prob := eq.leftNonnegative _ ((rowAction_mem_iff _ _ (.original i)).mpr iLt)
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (source.passiveBounds j hj i iLt).2 prob

private theorem rowPayoff_upper (source : SourcePayoffs rows columns a b)
    (eq : SimulationEquilibrium rows columns a b ε x y) {i : Nat} (hi : i < rows) :
    tablePayoff (columnsFor rows columns a) y (leftPayoff a (.original i)) ≤
      2 * activeColumnMass (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns) y := by
  rw [columnsFor, original_rowPayoff, activeColumnMass, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply add_le_add
  · apply List.sum_le_sum
    intro p hp
    have zs := eq.rightNonnegative _ (sum_mem hp)
    have ls := eq.rightNonnegative _ (part_mem hp false)
    have rs := eq.rightNonnegative _ (part_mem hp true)
    have sumTerm : (if i = p.row then 2 * y (.sum p.row) else 0) ≤ 2 * y (.sum p.row) := by
      split <;> linarith
    have partTerm (side : Bool) :
        (if a.entry i (p.column side) = Rational.one then y (.part p side) else 0) ≤ y (.part p side) := by
      split
      · exact le_refl _
      · exact eq.rightNonnegative _ (part_mem hp side)
    have lf := partTerm false
    have rt := partTerm true
    change (if a.entry i p.left = Rational.one then y (.part p false) else 0) ≤ _ at lf
    change (if a.entry i p.right = Rational.one then y (.part p true) else 0) ≤ _ at rt
    unfold rowContribution
    linarith
  · apply List.sum_le_sum
    intro j hj
    have prob := eq.rightNonnegative _ ((columnAction_mem_iff _ _ (.original j)).mpr hj)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (source.activeBounds i hi j (mem_untouchedColumns.mp hj).1).2 prob

private theorem available_mass_lower (source : SourcePayoffs rows columns a b)
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε) {s : Rat}
    (leftFloor : ∃ i ∈ rowsFor rows columns a, 240 * s ≤ tablePayoff (columnsFor rows columns a) y (leftPayoff a i))
    (rightFloor : ∃ j ∈ columnsFor rows columns a, 240 * s ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (epsSmall : ε < s) (lostSmall : ((pairs rows columns a).length : Rat) * ε < s)
    (unit : 25 * s < 1) :
    12 * s ≤ availableColumnMass (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns) y := by
  let selected := pairs rows columns a
  let untouched := untouchedColumns selected columns
  obtain ⟨i, hi, leftValue⟩ := leftFloor
  have alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j) := by
    obtain ⟨j, hj, value⟩ := rightFloor
    exact ⟨j, hj, by linarith⟩
  by_contra! tooSmall
  have limits : (selected.map fun p => y (.sum p.row) + y (.part p false) + y (.part p true)).sum ≤
      2 * (selected.map fun p => y (.part p false) + y (.part p true)).sum + (selected.length : Rat) * ε := by
    rw [← List.sum_map_mul_left, ← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const,
      ← List.sum_map_add]
    apply List.sum_le_sum
    intro p hp
    have balance := (abs_le.mp (sum_column_balanced eq nonnegative alternative hp)).2
    dsimp [Function.const]
    linarith
  have untouchedNonneg : 0 ≤ (untouched.map fun j => y (.original j)).sum := List.sum_nonneg (by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact eq.rightNonnegative _ ((columnAction_mem_iff _ _ (.original j)).mpr hj))
  have activeSmall : activeColumnMass selected untouched y < 25 * s := by
    change (selected.length : Rat) * ε < s at lostSmall
    change availableColumnMass selected untouched y < 12 * s at tooSmall
    unfold activeColumnMass availableColumnMass at *
    linarith
  have rowsZero (r : Nat) (hr : r < rows) : x (.original r) = 0 := by
    have mem : RowAction.original r ∈ rowsFor rows columns a := (rowAction_mem_iff _ _ _).mpr hr
    apply le_antisymm _ (eq.leftNonnegative _ mem)
    by_contra! plays
    have diff := eq.leftDeviation _ mem i hi plays
    have bound := rowPayoff_upper source eq hr
    change tablePayoff (columnsFor rows columns a) y (leftPayoff a (.original r)) ≤
      2 * activeColumnMass selected untouched y at bound
    linarith
  have triggersZero (p : Pair) (hp : p ∈ selected) (side : Bool) : y (.trigger p side) = 0 := by
    apply column_zero_of_payoff_zero eq alternative (trigger_mem hp side)
    rw [trigger_columnPayoff b selected rows x p side]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    rw [rowsZero r (List.mem_range.mp hr), zero_mul]
  have total := eq.rightSum
  change ((columnActions selected untouched).map y).sum = 1 at total
  rw [columnMass_eq, List.sum_eq_zero (fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    rw [triggersZero p hp false, triggersZero p hp true, add_zero]), add_zero] at total
  linarith

private theorem original_mass_lower (source : SourcePayoffs rows columns a b)
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε) {s : Rat}
    (rightFloor : ∃ j ∈ columnsFor rows columns a, 240 * s ≤ tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (epsSmall : ε < s) (lostSmall : ((pairs rows columns a).length : Rat) * ε < s)
    (unit : 25 * s < 1) : 12 * s ≤ originalRowMass rows x := by
  let selected := pairs rows columns a
  let untouched := untouchedColumns selected columns
  obtain ⟨j, hj, rightValue⟩ := rightFloor
  have alternative : ∃ c ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b c) :=
    ⟨j, hj, by linarith⟩
  by_contra! tooSmall
  have columnZero {c : ColumnAction} (hc : c ∈ columnsFor rows columns a)
      (bound : tablePayoff (rowsFor rows columns a) x (rightPayoff b c) ≤ 2 * originalRowMass rows x) : y c = 0 := by
    apply le_antisymm _ (eq.rightNonnegative _ hc)
    by_contra! plays
    have diff := eq.rightDeviation _ hc j hj plays
    linarith
  have originalZero (c : Nat) (hc : c ∈ untouched) : y (.original c) = 0 := by
    apply columnZero ((columnAction_mem_iff _ _ _).mpr hc)
    rw [original_columnPayoff b selected rows x c]
    exact columnPayoff_upper source eq (mem_untouchedColumns.mp hc).1
  have triggerZero (p : Pair) (hp : p ∈ selected) (side : Bool) : y (.trigger p side) = 0 := by
    apply columnZero (trigger_mem hp side)
    rw [trigger_columnPayoff b selected rows x p side]
    exact columnPayoff_upper source eq (pair_column_lt hp side)
  have partSmall (p : Pair) (hp : p ∈ selected) (side : Bool) : y (.part p side) ≤ 3 * ε := by
    by_contra! high
    have positive : 0 < y (.part p side) := by linarith
    have plays := retained_part_plays_trigger eq nonnegative alternative hp side positive
      (le_of_lt high) (pair_row_witness source hp eq.rightNonnegative)
    rw [triggerZero p hp side] at plays
    exact (lt_irrefl 0) plays
  have limit : (selected.map fun p => y (.sum p.row) + y (.part p false) + y (.part p true)).sum ≤
      (selected.length : Rat) * (13 * ε) := by
    rw [← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const]
    apply List.sum_le_sum
    intro p hp
    have balance := (abs_le.mp (sum_column_balanced eq nonnegative alternative hp)).2
    dsimp [Function.const]
    linarith [partSmall p hp false, partSmall p hp true]
  have triggersSum : (selected.map (fun p => y (.trigger p false) + y (.trigger p true))).sum = 0 :=
    List.sum_eq_zero (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      rw [triggerZero p hp false, triggerZero p hp true, add_zero])
  have untouchedSum : (untouched.map (fun c => y (.original c))).sum = 0 :=
    List.sum_eq_zero (fun z hz => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      exact originalZero c hc)
  have total := eq.rightSum
  change ((columnActions selected untouched).map y).sum = 1 at total
  rw [columnMass_eq, triggersSum, add_zero, activeColumnMass, untouchedSum, add_zero] at total
  change (selected.length : Rat) * ε < s at lostSmall
  rw [mul_comm 13 ε, ← mul_assoc] at limit
  linarith

private theorem cutoff_mass_loss (selected : List Pair) (untouched : List Nat) (y : ColumnAction → Rat)
    (ε : Rat) (nonnegative : 0 ≤ ε) :
    availableColumnMass selected untouched y ≤ retainedColumnMass selected untouched y ε +
      (selected.length : Rat) * (6 * ε) := by
  unfold availableColumnMass retainedColumnMass
  rw [add_right_comm, ← nsmul_eq_mul, ← List.sum_replicate, ← List.map_const, ← List.sum_map_add]
  apply add_le_add_left
  apply List.sum_le_sum
  intro p _
  dsimp [Function.const]
  linarith [le_cutoff_add ε (y (.part p false)) nonnegative, le_cutoff_add ε (y (.part p true)) nonnegative]

theorem recovery_mass_bounds (source : SourcePayoffs rows columns a b) (npos : 0 < max rows columns)
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (eq : SimulationEquilibrium rows columns a b ε x y) (nonnegative : 0 ≤ ε)
    (small : 1200 * ((max rows columns : Nat) : Rat)^2 * ε < 1) :
    1 / (100 * ((max rows columns : Nat) : Rat)) ≤ originalRowMass rows x ∧
      1 / (200 * ((max rows columns : Nat) : Rat)) ≤
        retainedColumnMass (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns) y ε := by
  let n := max rows columns
  let s : Rat := 1 / (1200 * (n : Rat))
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast npos
  have nRat : (0 : Rat) < n := by positivity
  have den : (0 : Rat) < 1200 * (n : Rat) := by positivity
  have scaled : (n : Rat) * ε < s := (lt_div_iff₀ den).mpr (by nlinarith only [small])
  have unscaled : ε ≤ (n : Rat) * ε := by simpa using mul_le_mul_of_nonneg_right nOne nonnegative
  have epsSmall : ε < s := unscaled.trans_lt scaled
  have count : (pairs rows columns a).length ≤ n := by
    have upper := List.length_filterMap_le (rowPair columns a) (List.range rows)
    rw [List.length_range] at upper
    exact upper.trans (le_max_left ..)
  have lostSmall : ((pairs rows columns a).length : Rat) * ε < s :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) nonnegative).trans_lt scaled
  have scaleSmall : s ≤ 1 / 1200 := (div_le_iff₀ den).mpr (by linarith)
  have unit : 25 * s < 1 := by linarith
  have response : 240 * s = 1 / (5 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have rawFloor : 12 * s = 1 / (100 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have retainedFloor : 6 * s = 1 / (200 * (n : Rat)) := by dsimp [s]; field_simp; norm_num
  have bounds := response_floors source npos shape eq
  rw [← Nat.cast_max, ← response] at bounds
  have original := original_mass_lower source eq nonnegative bounds.2 epsSmall lostSmall unit
  have available := available_mass_lower source eq nonnegative bounds.1 bounds.2 epsSmall lostSmall unit
  have cutoffLoss := cutoff_mass_loss (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns) y ε nonnegative
  rw [mul_comm 6 ε, ← mul_assoc] at cutoffLoss
  rw [← rawFloor, ← retainedFloor]
  exact ⟨original, by linarith⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
