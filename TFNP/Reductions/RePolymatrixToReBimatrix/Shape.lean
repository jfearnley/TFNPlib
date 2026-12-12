import TFNP.Reductions.RePolymatrixToReBimatrix.PrimaryBlock

/-!
# Row and column shapes of the Section 5 construction

Each primary row and column sees at most two entries from the
polymatrix block and exactly one secondary entry. Each secondary index
is linked to a single opposing index by the cyclic permutation. This
gives the cases in Appendix B.1.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix ReBimatrix

private theorem primary_index_count (n j : Nat) :
    (primaryMoves n).countP (fun a => a.index == j) = if j < n then 2 else 0 := by
  have count (indices : List Nat) :
      (indices.flatMap (fun i => [Move.primary i false, Move.primary i true])).countP
        (fun a => a.index == j) = 2 * indices.count j := by
    induction indices with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.count_eq_countP, List.countP_cons]
      by_cases same : i = j <;> simp [Move.index, same, List.count_eq_countP, Nat.mul_add, Nat.add_comm]
  rw [primaryMoves, count, List.nodup_range.count]
  simp [List.mem_range]

private theorem secondary_index_count (n j : Nat) :
    (secondaryMoves n).countP (fun a => a.index == j) = if n ≤ j ∧ j < indexCount n then 1 else 0 := by
  simp only [secondaryMoves, List.countP_map, Function.comp_def, Move.index]
  by_cases low : n ≤ j
  · have same (i : Nat) : (n + i == j) = (i == j - n) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    have range : j - n < n + 2 ↔ j < indexCount n := by unfold indexCount; omega
    simp only [same, ← List.count_eq_countP, List.nodup_range.count, List.mem_range, low, true_and, range]
  · have none (i : Nat) : (n + i == j) = false := by
      apply Bool.eq_false_iff.mpr
      intro equal
      have := beq_iff_eq.mp equal
      omega
    simp [none, low]

private def payAt (i : Nat) (q : Rational) (a : Move) : Rational :=
  if a.index == i then q else Rational.zero

private theorem values_at (xs : List Move) (i : Nat) (q : Rational) :
    ∀ v ∈ xs.map (payAt i q), v = Rational.zero ∨ v = q := by
  intro v member
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
  unfold payAt
  split <;> simp

private theorem count_at (xs : List Move) (i : Nat) (q : Rational) (pos : q.numerator ≠ 0) :
    nonzeroCount (xs.map (payAt i q)) = xs.countP (fun a => a.index == i) := by
  rw [nonzeroCount, List.countP_map]
  apply List.countP_congr
  intro a _
  simp only [Function.comp_def, payAt]
  split <;> simp_all [Rational.zero]

private theorem values_zero_of_count {xs : List Rational} {q : Rational} (pos : q.numerator ≠ 0)
    (values : ∀ v ∈ xs, v = Rational.zero ∨ v = q) (count : nonzeroCount xs = 0) :
    ∀ v ∈ xs, v = Rational.zero := by
  intro v member
  rcases values v member with zero | same
  · exact zero
  · exact ((List.countP_eq_zero.mp count) v member (bne_iff_ne.mpr (same.symm ▸ pos))).elim

private theorem count_eights (xs : List Rational)
    (values : ∀ q ∈ xs, q = Rational.zero ∨ q = eight) :
    xs.countP (·.numerator == 8) = nonzeroCount xs := by
  apply List.countP_congr
  intro q member
  rcases values q member with rfl | rfl <;> decide

private theorem count_eights_small (xs : List Rational) (values : ∀ q ∈ xs, SmallPayoff q) :
    xs.countP (·.numerator == 8) = 0 := by
  apply List.countP_eq_zero.mpr
  intro q member
  rcases values q member with rfl | rfl | rfl <;> decide

private theorem row_append (ps ss : List Rational)
    (pv : ∀ q ∈ ps, SmallPayoff q) (sv : ∀ q ∈ ss, q = Rational.zero ∨ q = Rational.one)
    (pc : nonzeroCount ps ≤ 2) (sc : nonzeroCount ss ≤ 1) : RowShape (ps ++ ss) := by
  refine Or.inl ⟨?_, ?_⟩
  · intro q h
    rcases List.mem_append.mp h with hp | hs
    · exact pv q hp
    · exact (sv q hs).elim Or.inl (fun eq => Or.inr (Or.inl eq))
  · rw [nonzeroCount, List.countP_append]
    exact (Nat.add_le_add pc sc).trans (by decide)

private theorem secondary_rowShape (n j : Nat) (inside : j < indexCount n) :
    RowShape (((primaryMoves n).map (payAt j eight)) ++ ((secondaryMoves n).map (payAt j Rational.one))) := by
  let ps := (primaryMoves n).map (payAt j eight)
  let ss := (secondaryMoves n).map (payAt j Rational.one)
  have pc : nonzeroCount ps = if j < n then 2 else 0 := by
    rw [count_at _ _ _ (by decide), primary_index_count]
  have sc : nonzeroCount ss = if n ≤ j ∧ j < indexCount n then 1 else 0 := by
    rw [count_at _ _ _ (by decide), secondary_index_count]
  by_cases first : j < n
  · have pCount : nonzeroCount ps = 2 := by simpa only [first, ite_true] using pc
    have sCount : nonzeroCount ss = 0 := by simp [not_le.mpr first] at sc; exact sc
    have zero := values_zero_of_count (by decide : Rational.one.numerator ≠ 0) (values_at _ _ _) sCount
    refine Or.inr ⟨?_, ?_⟩
    · intro q h
      exact (List.mem_append.mp h).elim (values_at _ _ _ q) (fun hs => Or.inl (zero q hs))
    · rw [nonzeroCount, List.countP_append]
      change nonzeroCount ps + nonzeroCount ss = 2
      omega
  · have pCount : nonzeroCount ps = 0 := by simpa only [first, ite_false] using pc
    have sCount : nonzeroCount ss = 1 := by simp [Nat.le_of_not_gt first, inside] at sc; exact sc
    have zero := values_zero_of_count (by decide : eight.numerator ≠ 0) (values_at _ _ _) pCount
    exact row_append ps ss (fun q h => Or.inl (zero q h)) (values_at _ _ _)
      (pCount.le.trans (by decide)) sCount.le

private theorem primary_colShape (xs : List Rational) (n i : Nat)
    (small : ∀ q ∈ xs, SmallPayoff q) (cap : nonzeroCount xs ≤ 2)
    (lo : n ≤ i) (hi : i < indexCount n) :
    ColumnShape (xs ++ (secondaryMoves n).map (payAt i eight)) := by
  let ys := (secondaryMoves n).map (payAt i eight)
  have yc : nonzeroCount ys = 1 := by
    rw [count_at _ _ _ (by decide), secondary_index_count, ite_eq_left ⟨lo, hi⟩]
  refine Or.inr ⟨?_, ?_, ?_⟩
  · intro q h
    rcases List.mem_append.mp h with hx | hy
    · exact Or.inl (small q hx)
    · exact (values_at _ _ _ q hy).elim (fun zero => Or.inl (Or.inl zero)) Or.inr
  · rw [List.countP_append, count_eights_small _ small, count_eights _ (values_at _ _ _), yc]
  · rw [nonzeroCount, List.countP_append]
    change nonzeroCount xs + nonzeroCount ys ≤ 3
    omega

private theorem secondary_colShape (n i : Nat) (inside : i < indexCount n) :
    ColumnShape (((primaryMoves n).map (payAt i Rational.one)) ++ ((secondaryMoves n).map (payAt i Rational.one))) := by
  refine Or.inl ⟨?_, ?_⟩
  · rw [← List.map_append]
    exact values_at _ _ _
  · have splitCount : nonzeroCount
        (((primaryMoves n).map (payAt i Rational.one)) ++ ((secondaryMoves n).map (payAt i Rational.one))) =
        nonzeroCount ((primaryMoves n).map (payAt i Rational.one)) +
          nonzeroCount ((secondaryMoves n).map (payAt i Rational.one)) := List.countP_append
    rw [splitCount, count_at _ _ _ (by decide), count_at _ _ _ (by decide),
      primary_index_count, secondary_index_count]
    by_cases first : i < n
    · simp [first, not_le.mpr first]
    · simp [first, Nat.le_of_not_gt first, inside]

private theorem reverse_shift {n offset i j : Nat} (offsetBound : offset ≤ indexCount n)
    (hi : i < indexCount n) (hj : j < indexCount n) :
    j = shiftIndex n offset i ↔ i = shiftIndex n (indexCount n - offset) j := by
  constructor
  · rintro rfl
    exact (shiftIndex_inverse n offset i offsetBound hi).symm
  · intro eq
    calc
      j = shiftIndex n (indexCount n - (indexCount n - offset)) (shiftIndex n (indexCount n - offset) j) :=
        (shiftIndex_inverse n (indexCount n - offset) j (Nat.sub_le ..) hj).symm
      _ = shiftIndex n offset i := by rw [Nat.sub_sub_self offsetBound, ← eq]

private theorem secondary_payoff_reverse {n offset i j : Nat} (offsetBound : offset ≤ indexCount n)
    (hi : i < indexCount n) (hj : j < indexCount n) (q : Rational) :
    (if j == shiftIndex n offset i then q else Rational.zero) =
      (if i == shiftIndex n (indexCount n - offset) j then q else Rational.zero) := by
  simp only [beq_iff_eq, reverse_shift offsetBound hi hj]

private theorem primary_form {n : Nat} {a : Move} (h : a ∈ primaryMoves n) : ∃ i bit, a = .primary i bit := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem secondary_form {n : Nat} {a : Move} (h : a ∈ secondaryMoves n) : ∃ i, a = .secondary i := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨n + i, rfl⟩

private theorem payoff_rowShape (x : RePolymatrix.Instance) (n offset : Nat) (which : Bool)
    (lo : n ≤ offset) (hi : offset ≤ n + 2) (a : Move) (belongs : a ∈ moves n) :
    RowShape ((moves n).map
      (payoff n offset (side x.val which) (side x.val (!which)) x.val.game.edges a)) := by
  let owners := side x.val which
  let neighbors := side x.val (!which)
  let j := shiftIndex n offset a.index
  have inside := shiftIndex_in_range n offset a.index
  have secondaryEq : (secondaryMoves n).map (payoff n offset owners neighbors x.val.game.edges a) =
      (secondaryMoves n).map (payAt j Rational.one) := by
    apply List.map_congr_left
    intro b hb
    obtain ⟨k, rfl⟩ := secondary_form hb
    cases a <;> rfl
  rw [moves, List.map_append, secondaryEq]
  cases a with
  | primary i bit =>
    have small : ∀ r ∈ (primaryMoves n).map (payoff n offset owners neighbors x.val.game.edges (.primary i bit)),
        SmallPayoff r := by
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, b, rfl⟩ := primary_form hb
      exact primary_small x owners[i]? neighbors[k]? bit b
    have same : (primaryMoves n).map (payoff n offset owners neighbors x.val.game.edges (.primary i bit)) =
        (primaryMoves n).map (payoff n 0 owners neighbors x.val.game.edges (.primary i bit)) := by
      apply List.map_congr_left
      intro b hb
      obtain ⟨k, b, rfl⟩ := primary_form hb
      rfl
    have cap := primary_row_count x n i bit which
    rw [← same] at cap
    have later : n ≤ j := primary_shifts_to_secondary n offset i lo hi (primary_of_mem_moves belongs)
    refine row_append _ _ small (values_at _ _ _) cap ?_
    rw [count_at _ _ _ (by decide), secondary_index_count, ite_eq_left ⟨later, inside⟩]
  | secondary i =>
    have primaryEq : (primaryMoves n).map (payoff n offset owners neighbors x.val.game.edges (.secondary i)) =
        (primaryMoves n).map (payAt j eight) := by
      apply List.map_congr_left
      intro b hb
      obtain ⟨k, b, rfl⟩ := primary_form hb
      rfl
    rw [primaryEq]
    exact secondary_rowShape n j inside

private theorem payoff_colShape (x : RePolymatrix.Instance) (n offset : Nat) (which : Bool)
    (lo : n ≤ offset) (hi : offset ≤ n + 2) (b : Move) (belongs : b ∈ moves n) :
    ColumnShape ((moves n).map
      (fun a => payoff n offset (side x.val which) (side x.val (!which)) x.val.game.edges a b)) := by
  let owners := side x.val which
  let neighbors := side x.val (!which)
  let inverse := indexCount n - offset
  let i := shiftIndex n inverse b.index
  have offsetBound : offset ≤ indexCount n := by unfold indexCount; omega
  have inside := shiftIndex_in_range n inverse b.index
  have later (a : Move) (ha : a ∈ moves n) (q : Rational) :
      (if b.index == shiftIndex n offset a.index then q else Rational.zero) = payAt i q a :=
    secondary_payoff_reverse offsetBound (index_of_mem_moves ha) (index_of_mem_moves belongs) q
  rw [moves, List.map_append]
  cases b with
  | primary j bit =>
    have small : ∀ r ∈ (primaryMoves n).map (fun a => payoff n offset owners neighbors x.val.game.edges a (.primary j bit)),
        SmallPayoff r := by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, a, rfl⟩ := primary_form ha
      exact primary_small x owners[k]? neighbors[j]? a bit
    have same : (primaryMoves n).map (fun a => payoff n offset owners neighbors x.val.game.edges a (.primary j bit)) =
        (primaryMoves n).map (fun a => payoff n 0 owners neighbors x.val.game.edges a (.primary j bit)) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨k, a, rfl⟩ := primary_form ha
      rfl
    have cap := primary_col_count x n j bit which
    rw [← same] at cap
    have secondaryEq :
        (secondaryMoves n).map (fun a => payoff n offset owners neighbors x.val.game.edges a (.primary j bit)) =
          (secondaryMoves n).map (payAt i eight) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨k, rfl⟩ := secondary_form ha
      exact later (.secondary k) (List.mem_append_right _ ha) eight
    rw [secondaryEq]
    have secondary : n ≤ i := primary_shifts_to_secondary n inverse j
      (by unfold inverse indexCount; omega) (by unfold inverse indexCount; omega) (primary_of_mem_moves belongs)
    exact primary_colShape _ n i small cap secondary inside
  | secondary j =>
    have primaryEq :
        (primaryMoves n).map (fun a => payoff n offset owners neighbors x.val.game.edges a (.secondary j)) =
          (primaryMoves n).map (payAt i Rational.one) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨k, bit, rfl⟩ := primary_form ha
      exact later (.primary k bit) (List.mem_append_left _ ha) Rational.one
    have secondaryEq :
        (secondaryMoves n).map (fun a => payoff n offset owners neighbors x.val.game.edges a (.secondary j)) =
          (secondaryMoves n).map (payAt i Rational.one) := by
      apply List.map_congr_left
      intro a ha
      obtain ⟨k, rfl⟩ := secondary_form ha
      exact later (.secondary k) (List.mem_append_right _ ha) Rational.one
    rw [primaryEq, secondaryEq]
    exact secondary_colShape n i inside

theorem payoffMatrix_shape (x : RePolymatrix.Instance) (n offset : Nat) (which : Bool)
    (lo : n ≤ offset) (hi : offset ≤ n + 2) :
    MatrixShape (moveCount n)
      (payoffMatrix n offset (side x.val which) (side x.val (!which)) x.val.game.edges) := by
  let m := payoffMatrix n offset (side x.val which) (side x.val (!which)) x.val.game.edges
  refine ⟨?_, ?_⟩
  · intro a ha
    let own := (moves n)[a]'(by simpa using ha)
    have row : ((List.range (moveCount n)).map (m.entry a)) =
        (moves n).map (payoff n offset (side x.val which) (side x.val (!which)) x.val.game.edges own) := by
      apply List.ext_getElem
      · simp
      · intro b hb _
        have bBound : b < moveCount n := by simpa only [List.length_map, List.length_range] using hb
        simp only [List.getElem_map, List.getElem_range]
        exact payoffMatrix_entry _ _ _ _ _ _ _ ha bBound
    rw [row]
    exact payoff_rowShape x n offset which lo hi own (List.getElem_mem _)
  · intro b hb
    let other := (moves n)[b]'(by simpa using hb)
    have col : ((List.range (moveCount n)).map fun a => m.entry a b) =
        (moves n).map (fun a => payoff n offset (side x.val which) (side x.val (!which)) x.val.game.edges a other) := by
      apply List.ext_getElem
      · simp
      · intro a ha _
        have aBound : a < moveCount n := by simpa only [List.length_map, List.length_range] using ha
        simp only [List.getElem_map, List.getElem_range]
        exact payoffMatrix_entry _ _ _ _ _ _ _ aBound hb
    rw [col]
    exact payoff_colShape x n offset which lo hi other (List.getElem_mem _)

theorem buildData_wellFormed (δ : Rational) (x : RePolymatrix.Instance) :
    ReBimatrix.WellFormed (bimatrixAccuracy δ.toRat) (buildData δ x.val) := by
  obtain ⟨count0, count1⟩ := buildGame_actionCount x.val
  refine ⟨⟨buildGame_valid x, ⟨rfl, _, rfl, rfl, rfl⟩,
    Rational.normalize_valid _, buildData_tolerance _ _⟩, count0.trans count1.symm, ?_⟩
  intro e he
  have size : (buildData δ x.val).actionCount = moveCount (sideSize x.val) := by
    simp only [buildData, BimatrixNash.Data.actionCount, count0, count1, max_self]
  have left := payoffMatrix_shape x (sideSize x.val) (sideSize x.val + 1) false (by omega) (by omega)
  have right := payoffMatrix_shape x (sideSize x.val) (sideSize x.val) true (by omega) (by omega)
  simp only [buildData, buildGame, List.mem_singleton] at he
  rw [size, he]
  exact ⟨left, right⟩

end TFNP.RePolymatrixToReBimatrix
