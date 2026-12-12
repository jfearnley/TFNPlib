import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageTwo
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneShape

/-!
# Payoff slices of the level-four simulation

A selected column contains one four and up to three ones, so its
second copy has an encoded two above which the gadget contributes a
single one. The original rows retain their nonzero payoffs, with each
four changed into a two.

## References

Batziou, Fearnley, Ghosh and Savani, proof of Lemma 7 in
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A7).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount)

theorem SameNonzero.stageTwoRow {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageTwo.RowShape xs) :
    BimatrixStageTwo.RowShape ys := by
  rcases shape with ⟨low, count⟩ | ⟨medium, twoCount, count⟩ | ⟨high, count⟩
  · exact Or.inl ⟨same.all valid (Or.inl rfl) low, same.nonzeroCount ▸ count⟩
  · exact Or.inr (Or.inl ⟨same.all valid (Or.inl rfl) medium,
      same.valueCount two (by decide) ▸ twoCount, same.nonzeroCount ▸ count⟩)
  · exact Or.inr (Or.inr ⟨same.all valid (Or.inl rfl) high, same.nonzeroCount ▸ count⟩)

theorem SameNonzero.stageTwoColumn {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageTwo.ColumnShape xs) :
    BimatrixStageTwo.ColumnShape ys :=
  ⟨same.all valid (Or.inl rfl) shape.1, same.valueCount two (by decide) ▸ shape.2.1,
    same.nonzeroCount ▸ shape.2.2⟩

theorem selectedFour_source {a : PayoffMatrix} {n j : Nat} (length : a.length = n)
    (shape : BimatrixStageOne.MatrixShape n a)
    (hj : j ∈ ((List.range n).partition (selectedColumn .four a)).1) :
    let xs := (List.range n).map fun i => a.entry i j
    (∀ q ∈ xs, ZeroOrOne q ∨ q = four) ∧ xs.countP (· == four) = 1 ∧ nonzeroCount xs ≤ 4 := by
  obtain ⟨inside, picked⟩ := partition_selected.mp hj
  rcases shape.2 j inside with ⟨low, _, _⟩ | large
  · obtain ⟨i, hi, value⟩ := (selectedColumn_iff .four a j).mp picked
    have member : four ∈ (List.range n).map (fun r => a.entry r j) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (length ▸ hi), value⟩
    exact ((by unfold SmallPayoff; decide : ¬ SmallPayoff four) (low _ member)).elim
  · exact large

theorem unselectedFour_source {a : PayoffMatrix} {n j : Nat} (length : a.length = n)
    (shape : BimatrixStageOne.MatrixShape n a)
    (hj : j ∈ ((List.range n).partition (selectedColumn .four a)).2) :
    let xs := (List.range n).map fun i => a.entry i j
    (∀ q ∈ xs, SmallPayoff q) ∧ xs.countP (· == two) ≤ 1 ∧ nonzeroCount xs ≤ 3 := by
  obtain ⟨inside, skipped⟩ := partition_untouched.mp hj
  rcases shape.2 j inside with small | ⟨_, count, _⟩
  · exact small
  · have one : 0 < ((List.range n).map fun i => a.entry i j).countP (· == four) := by
      simpa only [count] using (by decide : 0 < 1)
    obtain ⟨q, hq, eq⟩ := List.countP_pos_iff.mp one
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have picked := (selectedColumn_iff .four a j).mpr
      ⟨i, length.symm ▸ List.mem_range.mp hi, beq_iff_eq.mp eq⟩
    rw [skipped] at picked
    contradiction

private theorem ones_fours_count (xs : List Rational)
    (allowed : ∀ q ∈ xs, ZeroOrOne q ∨ q = four) :
    nonzeroCount xs = xs.countP (· == Rational.one) + xs.countP (· == four) := by
  induction xs with
  | nil => rfl
  | cons q rest ih =>
    have here := allowed q (List.mem_cons_self ..)
    have tail := ih (fun v h => allowed v (List.mem_cons_of_mem q h))
    unfold nonzeroCount at tail ⊢
    simp only [List.countP_cons, tail]
    rcases here with (rfl | rfl) | rfl <;>
      simp [four, Rational.zero, Rational.one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem firstFour_values (xs : List Rational) :
    ∀ q ∈ nonzeroPayoffs (xs.map (encodingPart .four false)), q = Rational.one := by
  intro q hq
  have ⟨member, nz⟩ := List.mem_filter.mp hq
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp member
  unfold encodingPart at nz ⊢
  simp only [Bool.false_eq_true, ite_false] at nz ⊢
  by_cases h : q == Rational.one
  · exact ite_eq_left h
  · rw [ite_eq_right h] at nz
    exact ((by decide : ¬ ((Rational.zero.numerator != 0) = true)) nz).elim

private theorem firstFour_length (xs : List Rational)
    (allowed : ∀ q ∈ xs, ZeroOrOne q ∨ q = four) :
    (nonzeroPayoffs (xs.map (encodingPart .four false))).length = xs.countP (· == Rational.one) := by
  rw [nonzeroPayoffs_length, nonzeroCount, List.countP_map]
  apply List.countP_congr
  intro q hq
  rcases allowed q hq with (rfl | rfl) | rfl <;> decide

private theorem secondFour_values (xs : List Rational)
    (allowed : ∀ q ∈ xs, ZeroOrOne q ∨ q = four) (unique : xs.countP (· == four) = 1) :
    nonzeroPayoffs (xs.map (encodingPart .four true)) = [two] := by
  have size : (nonzeroPayoffs (xs.map (encodingPart .four true))).length = 1 := by
    rw [nonzeroPayoffs_length, nonzeroCount, List.countP_map, ← unique]
    apply List.countP_congr
    intro q hq
    rcases allowed q hq with (rfl | rfl) | rfl <;> decide
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.mp size
  have member : q ∈ nonzeroPayoffs (xs.map (encodingPart .four true)) := by rw [eq]; simp
  obtain ⟨v, hv, same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  have nz := (List.mem_filter.mp member).2
  subst q
  rcases allowed v hv with (rfl | rfl) | rfl
  · exact (by decide : ¬ ((encodingPart .four true Rational.zero).numerator != 0) = true) nz |>.elim
  · exact (by decide : ¬ ((encodingPart .four true Rational.one).numerator != 0) = true) nz |>.elim
  · exact eq

theorem stageTwo_selected_slices (xs : List Rational) (allowed : ∀ q ∈ xs, ZeroOrOne q ∨ q = four)
    (unique : xs.countP (· == four) = 1) (count : nonzeroCount xs ≤ 4) :
    BimatrixStageTwo.ColumnShape (two :: nonzeroPayoffs (xs.map (encodingPart .four false))) ∧
      nonzeroPayoffs (xs.map (encodingPart .four true)) = [two] := by
  refine ⟨⟨?_, ?_, ?_⟩, secondFour_values xs allowed unique⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | inTail
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (firstFour_values xs q inTail))
  · have none : (nonzeroPayoffs (xs.map (encodingPart .four false))).countP (· == two) = 0 := by
      apply List.countP_eq_zero.mpr
      intro q hq
      rw [firstFour_values xs q hq]
      decide
    rw [List.countP_cons, none]
    decide
  · have length := firstFour_length xs allowed
    have all := ones_fours_count xs allowed
    rw [unique] at all
    have bound := List.countP_le_length (p := fun q : Rational => q.numerator != 0)
      (l := two :: nonzeroPayoffs (xs.map (encodingPart .four false)))
    unfold nonzeroCount
    simp only [List.length_cons] at bound
    omega

private def lowerFour (q : Rational) : Rational :=
  if q == four then two else q

private theorem stageTwo_lowered_row (xs : List Rational) (src : BimatrixStageOne.RowShape xs) :
    BimatrixStageTwo.RowShape (xs.map lowerFour) := by
  have unchanged (allowed : ∀ q ∈ xs, SmallPayoff q) : xs.map lowerFour = xs := by
    calc
      xs.map lowerFour = xs.map id := by
        apply List.map_congr_left
        intro q hq
        rcases allowed q hq with rfl | rfl | rfl <;> decide
      _ = xs := List.map_id xs
  rcases src with ⟨low, count⟩ | ⟨medium, oneTwo, count⟩ | ⟨high, count⟩
  · rw [unchanged (fun q hq => (low q hq).elim Or.inl (fun h => Or.inr (Or.inl h)))]
    exact Or.inl ⟨low, count⟩
  · rw [unchanged medium]
    exact Or.inr (Or.inl ⟨medium, oneTwo, count⟩)
  · have conserved : nonzeroCount (xs.map lowerFour) = nonzeroCount xs := by
      unfold nonzeroCount
      rw [List.countP_map]
      apply List.countP_congr
      intro q hq
      rcases high q hq with rfl | rfl <;> decide
    refine Or.inr (Or.inr ⟨?_, conserved.trans count⟩)
    intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    rcases high v hv with rfl | rfl <;> decide

/-- The nonzero values of an original row are preserved, with each four
lowered to a two. -/
theorem stageTwo_original_slice (m : PayoffMatrix) (selected untouched : List Nat) (i : Nat)
    (source : BimatrixStageOne.RowShape ((selected ++ untouched).map (m.entry i)))
    (picked : ∀ j ∈ selected, ZeroOrOne (m.entry i j) ∨ m.entry i j = four)
    (skipped : ∀ j ∈ untouched, SmallPayoff (m.entry i j))
    (valid : ∀ q ∈ (columnActions selected untouched).map (leftPayoff .four m (.original i)),
      q.valid = true) :
    BimatrixStageTwo.RowShape ((columnActions selected untouched).map (leftPayoff .four m (.original i))) := by
  let xs := (selected ++ untouched).map (m.entry i)
  have eq : nonzeroPayoffs ((columnActions selected untouched).map (leftPayoff .four m (.original i))) =
      nonzeroPayoffs (xs.map lowerFour) := by
    simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
      List.filter_flatMap, xs]
    rw [List.map_map, List.map_map, List.map_map]
    congr 1
    · rw [List.map_eq_flatMap (l := selected), List.filter_flatMap]
      apply List.flatMap_congr
      intro j hj
      simp only [List.map_cons, List.map_nil, leftPayoff, Function.comp_def]
      rcases picked j hj with (eq | eq) | eq <;> rw [eq] <;> decide
    · apply congrArg (List.filter (fun q : Rational => q.numerator != 0))
      apply List.map_congr_left
      intro j hj
      change m.entry i j = lowerFour (m.entry i j)
      rcases skipped j hj with eq | eq | eq <;> rw [eq] <;> decide
  have same : SameNonzero (xs.map lowerFour)
      ((columnActions selected untouched).map (leftPayoff .four m (.original i))) :=
    List.Perm.of_eq eq.symm
  exact same.stageTwoRow valid (stageTwo_lowered_row xs source)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
