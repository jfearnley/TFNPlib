import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.PassiveSlices
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ShapeInputs

/-!
# Payoff slices of the active matrix in the dual simulation

Each pair's common row exchanges its two twos for one. The other
original rows keep their nonzero payoffs and the gadget rows and columns
have explicit, short payoff lists.

## References

Batziou, Fearnley, Ghosh and Savani, Lemma 8 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A7).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount)
open TypeOneColumnSimulation (nonzeroPayoffs SameNonzero nonzeroPayoffs_perm)

variable {rows columns : Nat} {a : PayoffMatrix} {p : Pair}

private theorem original_single {f : Nat → Rational} {i : Nat} {q : Rational} (hi : i < rows)
    (nz : q.numerator ≠ 0) (value : ∀ j < rows, f j = if j = i then q else Rational.zero) :
    nonzeroPayoffs ((List.range rows).map f) = [q] := by
  let kept := (List.range rows).filter fun j => (f j).numerator != 0
  have member (j : Nat) : j ∈ kept ↔ j = i := by
    constructor
    · intro mem
      obtain ⟨hj, h⟩ := List.mem_filter.mp mem
      by_contra diff
      rw [value j (List.mem_range.mp hj), ite_eq_right diff] at h
      exact (by decide : ¬ (Rational.zero.numerator != 0) = true) h
    · rintro rfl
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa [value _ hi] using nz⟩
  have size : kept.length ≤ 1 :=
    (List.nodup_range.filter _).length_le_of_subset (l₂ := [i]) fun j hj => List.mem_singleton.mpr ((member j).mp hj)
  have pos : 0 < kept.length := List.length_pos_of_mem ((member i).mpr rfl)
  obtain ⟨j, eq⟩ := List.length_eq_one_iff.mp (show kept.length = 1 by omega)
  have same := (member j).mp (eq ▸ List.mem_cons_self ..)
  subst j
  rw [nonzeroPayoffs, List.filter_map]
  change kept.map f = [q]
  simp [eq, value i hi]

theorem active_gadget_row (hp : p ∈ pairs rows columns a) (side second : Bool) :
    nonzeroPayoffs ((columnsFor rows columns a).map (leftPayoff a (.gadget p.row side second))) =
      if second then [Rational.one, Rational.one, Rational.one] else [Rational.one, Rational.one] := by
  simp only [columnsFor, columnActions, List.map_append, nonzeroPayoffs, List.filter_append,
    List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [leftPayoff, Ne.symm different, Rational.zero])]
  cases side <;> cases second <;> simp [List.map_map, Function.comp_def, leftPayoff, Rational.zero, Rational.one]

theorem active_sum_column (hp : p ∈ pairs rows columns a) :
    nonzeroPayoffs ((rowsFor rows columns a).map (fun r => leftPayoff a r (.sum p.row))) =
      [Rational.one, Rational.one, two] := by
  simp only [rowsFor, rowActions, List.map_append, nonzeroPayoffs, List.filter_append,
    List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [leftPayoff, different, Rational.zero])]
  rw [List.map_map]
  simp only [Function.comp_def]
  have old := original_single (rows := rows) (pairs_info hp).1 (by decide : two.numerator ≠ 0)
    (f := fun i => leftPayoff a (.original i) (.sum p.row)) (by intros; simp [leftPayoff])
  change _ ++ nonzeroPayoffs _ = _
  rw [old]
  simp [leftPayoff, Rational.zero, Rational.one]

theorem active_part_column (shape : StageTwoMatrix rows columns a) (hp : p ∈ pairs rows columns a) (side : Bool) :
    nonzeroPayoffs ((rowsFor rows columns a).map (fun r => leftPayoff a r (.part p side))) =
      [Rational.one, Rational.one, Rational.one] := by
  simp only [rowsFor, rowActions, List.map_append, nonzeroPayoffs, List.filter_append,
    List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [leftPayoff, different, Rational.zero])]
  rw [List.map_map]
  simp only [Function.comp_def]
  obtain ⟨u, hu, one⟩ := paired_column_one shape hp side
  have old := original_single (rows := rows) hu (by decide : Rational.one.numerator ≠ 0)
    (f := fun i => leftPayoff a (.original i) (.part p side)) (by
      intro i hi
      simp [leftPayoff, one i hi])
  change _ ++ nonzeroPayoffs _ = _
  rw [old]
  simp [leftPayoff, Rational.zero, Rational.one]

theorem active_trigger_column (hp : p ∈ pairs rows columns a) (side : Bool) :
    nonzeroPayoffs ((rowsFor rows columns a).map (fun r => leftPayoff a r (.trigger p side))) =
      [Rational.one, Rational.one] := by
  simp only [rowsFor, rowActions, List.map_append, nonzeroPayoffs, List.filter_append,
    List.map_flatMap, List.filter_flatMap]
  rw [flatMap_at_pair hp _ (fun q _ different => by simp [leftPayoff, different, Rational.zero])]
  cases side <;> simp [List.map_map, Function.comp_def, leftPayoff, Rational.zero, Rational.one]

theorem active_untouched_column (a : PayoffMatrix) (selected : List Pair) (rows j : Nat) :
    nonzeroPayoffs ((rowActions selected rows).map (fun r => leftPayoff a r (.original j))) =
      nonzeroPayoffs ((List.range rows).map (fun i => a.entry i j)) := by
  simp [nonzeroPayoffs, rowActions, List.map_append, List.filter_append, List.map_flatMap,
    List.filter_flatMap, List.map_map, Function.comp_def, leftPayoff, Rational.zero]

theorem active_unpaired_row (shape : StageTwoMatrix rows columns a) {i : Nat} (hi : i < rows)
    (different : ∀ p ∈ pairs rows columns a, p.row ≠ i) :
    SameNonzero ((List.range columns).map (a.entry i))
      ((columnsFor rows columns a).map (leftPayoff a (.original i))) := by
  let selected := pairs rows columns a
  let untouched := untouchedColumns selected columns
  have sliceEq : nonzeroPayoffs ((columnActions selected untouched).map (leftPayoff a (.original i))) =
      nonzeroPayoffs (((selected.flatMap fun p => [p.left, p.right]) ++ untouched).map (a.entry i)) := by
    simp only [columnActions, nonzeroPayoffs, List.map_append, List.filter_append, List.map_flatMap,
      List.filter_flatMap, List.map_map, Function.comp_def, leftPayoff]
    congr 1
    apply List.flatMap_congr
    intro p hp
    have preserved (side : Bool) : (if a.entry i (p.column side) = Rational.one
        then Rational.one else Rational.zero) = a.entry i (p.column side) := by
      have hj := pair_column_lt hp side
      have src := (shape.column _ hj).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      have twoAt : a.entry p.row (p.column side) = two := by
        cases side
        · exact (pairs_info hp).2.2.2.2.1
        · exact (pairs_info hp).2.2.2.2.2
      have twoOnly := two_row_unique (shape.column _ hj) (pairs_info hp).1 twoAt i hi
      rcases src with zero | one | twoEq
      · rw [zero, ite_eq_right (by decide : Rational.zero ≠ Rational.one)]
      · rw [one, ite_eq_left rfl]
      · exact (different p hp (twoOnly.mp twoEq).symm).elim
    have l := preserved false
    have r := preserved true
    change (if a.entry i p.left = Rational.one then Rational.one else Rational.zero) = a.entry i p.left at l
    change (if a.entry i p.right = Rational.one then Rational.one else Rational.zero) = a.entry i p.right at r
    simp [leftPayoff, Pair.column, Ne.symm (different p hp), l, r]
    rw [show [Rational.zero, a.entry i p.left, a.entry i p.right, Rational.zero, Rational.zero] =
      [Rational.zero] ++ [a.entry i p.left, a.entry i p.right] ++ [Rational.zero, Rational.zero] from rfl,
      List.filter_append, List.filter_append]
    simp [Rational.zero]
  change List.Perm _ (nonzeroPayoffs ((columnActions selected untouched).map _))
  rw [sliceEq]
  exact (nonzeroPayoffs_perm ((columnPartition_perm shape.column).map _)).symm

theorem active_paired_row {i : Nat} (hi : i < rows)
    (allowed : ∀ q ∈ (List.range columns).map (a.entry i), q = Rational.zero ∨ q = two)
    (size : nonzeroCount ((List.range columns).map (a.entry i)) = 2) :
    nonzeroPayoffs ((columnsFor rows columns a).map (leftPayoff a (.original i))) = [two] := by
  let found := (List.range columns).filter (fun j => a.entry i j == two)
  have same : found.length = nonzeroCount ((List.range columns).map (a.entry i)) := by
    dsimp [found]
    rw [← List.countP_eq_length_filter, nonzeroCount, List.countP_map]
    simp only [Function.comp_def]
    apply List.countP_congr
    intro j hj
    rcases allowed _ (List.mem_map.mpr ⟨j, hj, rfl⟩) with zero | large
    · rw [zero]; decide
    · rw [large]; decide
  obtain ⟨l, r, eq⟩ := List.length_eq_two.mp (same.trans size)
  let p : Pair := ⟨i, l, r⟩
  have hp : p ∈ pairs rows columns a := List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by
    show rowPair columns a i = some p
    unfold rowPair
    rw [← show found = (List.range columns).filter (fun j => a.entry i j == two) from rfl, eq]⟩
  have noOne (j : Nat) (hj : j < columns) : a.entry i j ≠ Rational.one := by
    rcases allowed _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) with zero | large
    · rw [zero]; decide
    · rw [large]; decide
  have untouchedZero (j : Nat) (hj : j ∈ untouchedColumns (pairs rows columns a) columns) : a.entry i j = Rational.zero := by
    obtain ⟨range, omitted⟩ := mem_untouchedColumns.mp hj
    rcases allowed _ (List.mem_map.mpr ⟨j, List.mem_range.mpr range, rfl⟩) with zero | large
    · exact zero
    · have mem : j ∈ found := List.mem_filter.mpr ⟨List.mem_range.mpr range, beq_iff_eq.mpr large⟩
      rw [eq, List.mem_cons, List.mem_singleton] at mem
      rcases mem with e | e
      · exact (omitted p hp false e.symm).elim
      · exact (omitted p hp true e.symm).elim
  simp only [columnsFor, columnActions, nonzeroPayoffs, List.map_append, List.filter_append,
    List.map_flatMap, List.filter_flatMap, List.map_map, Function.comp_def]
  rw [flatMap_at_pair hp _ (fun q hq diff => by
    change q.row ≠ i at diff
    exact by
      have hl : a.entry i q.left ≠ Rational.one := noOne _ (pair_column_lt hq false)
      have hr : a.entry i q.right ≠ Rational.one := noOne _ (pair_column_lt hq true)
      simp [leftPayoff, Ne.symm diff, Pair.column, hl, hr, Rational.zero])]
  · have zeroTail : ((untouchedColumns (pairs rows columns a) columns).map
        (fun j => leftPayoff a (.original i) (.original j))).filter (·.numerator != 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      simp [leftPayoff, untouchedZero j hj, Rational.zero]
    rw [zeroTail]
    have hl := noOne _ (pair_column_lt hp false)
    have hr := noOne _ (pair_column_lt hp true)
    simp [p, leftPayoff, hl, hr, Rational.zero, two]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
