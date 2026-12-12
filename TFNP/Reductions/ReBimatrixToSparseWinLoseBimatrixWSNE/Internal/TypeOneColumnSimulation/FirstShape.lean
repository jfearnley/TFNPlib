import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Slices

/-!
# Stage-one payoff bounds for the initial type-one simulation

At level eight, a selected source column has exactly one eight and at
most two other nonzero payoffs. On the first gadget column the original
part retains only ones. On the second, the eight becomes a four and
each two becomes a one. Original rows preserve their nonzero counts and have their
remaining payoffs reduced to ones or fours. See Appendix G, Lemma 5.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount eight)

theorem nonzeroPayoffs_length (xs : List Rational) :
    (nonzeroPayoffs xs).length = nonzeroCount xs := List.countP_eq_length_filter.symm

theorem countP_nonzeroPayoffs (xs : List Rational) (p : Rational → Bool)
    (nonzero : ∀ q ∈ xs, p q → q.numerator ≠ 0) :
    (nonzeroPayoffs xs).countP p = xs.countP p := by
  rw [nonzeroPayoffs, List.countP_filter]
  apply List.countP_congr
  intro q hq
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨And.left, fun hp => ⟨hp, nonzero q hq hp⟩⟩

private theorem count_value_nonzeroPayoffs (xs : List Rational) (q : Rational)
    (nonzero : q.numerator ≠ 0) :
    (nonzeroPayoffs xs).countP (· == q) = xs.countP (· == q) :=
  countP_nonzeroPayoffs _ _ (fun _ _ equal => beq_iff_eq.mp equal ▸ nonzero)

private theorem ones_below_nonzero (xs : List Rational)
    (source : ∀ q ∈ xs, SmallPayoff q ∨ q = eight) :
    xs.countP (· == Rational.one) + xs.countP (·.numerator == 8) ≤ nonzeroCount xs := by
  induction xs with
  | nil => decide
  | cons a rest ih =>
    have tail := ih (fun q hq => source q (List.mem_cons_of_mem _ hq))
    have step : ((if a == Rational.one then 1 else 0) : Nat) +
        (if a.numerator == 8 then 1 else 0) ≤ (if a.numerator != 0 then 1 else 0) := by
      rcases source a (List.mem_cons_self ..) with (rfl | rfl | rfl) | rfl <;> decide
    simp only [nonzeroCount, List.countP_cons] at tail ⊢
    omega

private theorem firstPart_length (xs : List Rational)
    (source : ∀ q ∈ xs, SmallPayoff q ∨ q = eight) :
    (nonzeroPayoffs (xs.map (encodingPart .eight false))).length = xs.countP (· == Rational.one) := by
  rw [nonzeroPayoffs_length, nonzeroCount, List.countP_map]
  apply List.countP_congr
  intro q hq
  rcases source q hq with (rfl | rfl | rfl) | rfl <;> decide

private theorem secondPart_length (xs : List Rational)
    (source : ∀ q ∈ xs, SmallPayoff q ∨ q = eight) :
    (nonzeroPayoffs (xs.map (encodingPart .eight true))).length ≤ nonzeroCount xs := by
  rw [nonzeroPayoffs_length, nonzeroCount, List.countP_map]
  apply List.countP_mono_left
  intro q hq
  rcases source q hq with (rfl | rfl | rfl) | rfl <;> decide

private theorem secondPart_quartets (xs : List Rational)
    (source : ∀ q ∈ xs, SmallPayoff q ∨ q = eight) :
    (nonzeroPayoffs (xs.map (encodingPart .eight true))).countP (· == four) =
      xs.countP (·.numerator == 8) := by
  rw [count_value_nonzeroPayoffs _ _ (by decide), List.countP_map]
  apply List.countP_congr
  intro q hq
  rcases source q hq with (rfl | rfl | rfl) | rfl <;> decide

/-- The first and second columns of a selected block satisfy the
stage-one column shapes after the zeros are removed. -/
theorem first_encoded_columns_shape (xs : List Rational)
    (source : ∀ q ∈ xs, SmallPayoff q ∨ q = eight)
    (high : xs.countP (·.numerator == 8) = 1) (count : nonzeroCount xs ≤ 3) :
    BimatrixStageOne.ColumnShape (two :: nonzeroPayoffs (xs.map (encodingPart .eight false))) ∧
      BimatrixStageOne.ColumnShape (Rational.one :: nonzeroPayoffs (xs.map (encodingPart .eight true))) := by
  let first := nonzeroPayoffs (xs.map (encodingPart .eight false))
  let second := nonzeroPayoffs (xs.map (encodingPart .eight true))
  have fo (q : Rational) (h : q ∈ first) : q = Rational.one := by
    have member := List.mem_filter.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member.1
    rcases source x hx with (rfl | rfl | rfl) | rfl <;>
      first | decide | exact ((by decide : ¬ _) member.2).elim
  have so (q : Rational) (h : q ∈ second) : q = Rational.one ∨ q = four := by
    have member := List.mem_filter.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member.1
    rcases source x hx with (rfl | rfl | rfl) | rfl <;>
      first | decide | exact ((by decide : ¬ _) member.2).elim
  have sizeFirst : first.length ≤ 2 := by
    have disjoint := ones_below_nonzero xs source
    rw [high] at disjoint
    rw [show first.length = xs.countP (· == Rational.one) from firstPart_length xs source]
    omega
  have sizeSecond : second.length ≤ 3 := (secondPart_length xs source).trans count
  change BimatrixStageOne.ColumnShape (two :: first) ∧ BimatrixStageOne.ColumnShape (Rational.one :: second)
  constructor
  · apply Or.inl
    refine ⟨?_, ?_, (List.countP_le_length (p := fun q : Rational => q.numerator != 0)).trans ?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | rest
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (fo q rest))
    · have none : first.countP (· == two) = 0 := List.countP_eq_zero.mpr (by
        intro q h
        rw [fo q h]
        decide)
      rw [List.countP_cons, none]
      decide
    · simp only [List.length_cons]
      omega
  · refine Or.inr ⟨?_, ?_, (List.countP_le_length (p := fun q : Rational => q.numerator != 0)).trans ?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | rest
      · exact Or.inl (Or.inr rfl)
      · exact (so q rest).elim (fun eq => Or.inl (Or.inr eq)) Or.inr
    · have quads : second.countP (· == four) = 1 := (secondPart_quartets xs source).trans high
      rw [List.countP_cons, quads]
      decide
    · simp only [List.length_cons]
      omega

theorem untouchedColumn_zeroOrOne (m : PayoffMatrix) (j : Nat)
    (shape : ReBimatrix.ColumnShape ((List.range m.length).map fun i => m.entry i j))
    (untouched : selectedColumn .eight m j = false) :
    ∀ i < m.length, ZeroOrOne (m.entry i j) := by
  rcases shape with ⟨small, _, _⟩ | ⟨all, high, _⟩
  · intro i hi
    exact small _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · have absent : ((List.range m.length).map fun i => m.entry i j).countP (·.numerator == 8) = 0 := by
      apply List.countP_eq_zero.mpr
      intro q h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      rcases all _ h with (eq | eq | eq) | eq
      · rw [eq]; decide
      · rw [eq]; decide
      · rw [eq]; decide
      · have picked := (selectedColumn_iff .eight m j).mpr ⟨i, List.mem_range.mp hi, eq⟩
        rw [untouched] at picked
        contradiction
    rw [absent] at high
    contradiction

private def lowerEight (q : Rational) : Rational :=
  if q == eight then four else if q == two then Rational.one else q

/-- Encoding a row preserves its old nonzero count, with ones for the
small payoffs and fours for the eights. Here the input row is read in
partition order and every untouched column contains only zeros or ones. -/
theorem active_original_row_shape (m : PayoffMatrix) (selected untouched : List Nat) (i : Nat)
    (source : ReBimatrix.RowShape ((selected ++ untouched).map (m.entry i)))
    (plain : ∀ j ∈ untouched, ZeroOrOne (m.entry i j)) :
    BimatrixStageOne.RowShape
      (nonzeroPayoffs ((columnActions selected untouched).map (leftPayoff .eight m (.original i)))) := by
  let xs := (selected ++ untouched).map (m.entry i)
  have allowed (q : Rational) (h : q ∈ xs) : SmallPayoff q ∨ q = eight := by
    rcases source with ⟨small, _⟩ | ⟨large, _⟩
    · exact Or.inl (small q h)
    · exact (large q h).elim (fun zero => Or.inl (Or.inl zero)) Or.inr
  have eq : nonzeroPayoffs ((columnActions selected untouched).map (leftPayoff .eight m (.original i))) =
      nonzeroPayoffs (xs.map lowerEight) := by
    simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
      List.filter_flatMap, xs]
    rw [List.map_map, List.map_map, List.map_map]
    congr 1
    · rw [List.map_eq_flatMap (l := selected), List.filter_flatMap]
      apply List.flatMap_congr
      intro j hj
      have h := allowed (m.entry i j) (List.mem_map.mpr ⟨j, List.mem_append_left _ hj, rfl⟩)
      simp only [List.map_cons, List.map_nil, leftPayoff, Function.comp_def]
      rcases h with (eq | eq | eq) | eq <;> rw [eq] <;> decide
    · apply congrArg (List.filter (fun q : Rational => q.numerator != 0))
      apply List.map_congr_left
      intro j hj
      change m.entry i j = lowerEight (m.entry i j)
      rcases plain j hj with eq | eq <;> rw [eq] <;> decide
  have count : nonzeroCount (nonzeroPayoffs (xs.map lowerEight)) = nonzeroCount xs := by
    unfold nonzeroCount
    rw [countP_nonzeroPayoffs _ _ (fun _ _ h => bne_iff_ne.mp h), List.countP_map]
    apply List.countP_congr
    intro q hq
    rcases allowed q hq with (rfl | rfl | rfl) | rfl <;> decide
  rw [eq]
  rcases source with ⟨small, n⟩ | ⟨large, n⟩
  · refine Or.inl ⟨?_, count.trans_le n⟩
    intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    rcases small v hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · refine Or.inr (Or.inr ⟨?_, count.trans n⟩)
    intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    rcases large v hv with rfl | rfl <;> decide

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
