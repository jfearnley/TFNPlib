import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Construction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.InputConditions

/-!
# Selection of paired columns

The row scan picks out all pairs of twos. At most one two per column
ensures that the selected pairs use disjoint sets of columns.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

private theorem rowPair_info {a : PayoffMatrix} {columns i : Nat} {p : Pair}
    (selected : rowPair columns a i = some p) :
    p.row = i ∧ p.left < columns ∧ p.right < columns ∧ p.left ≠ p.right ∧
      a.entry i p.left = two ∧ a.entry i p.right = two := by
  unfold rowPair at selected
  split at selected
  next j k found =>
    have pairEq : p = ⟨i, j, k⟩ := (Option.some.inj selected).symm
    subst p
    have nodup := (List.nodup_range (n := columns)).filter (fun c => a.entry i c == two)
    rw [found] at nodup
    have left : j ∈ (List.range columns).filter (fun c => a.entry i c == two) := by simp [found]
    have right : k ∈ (List.range columns).filter (fun c => a.entry i c == two) := by simp [found]
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at left right
    exact ⟨rfl, left.1, right.1, by simpa using nodup, left.2, right.2⟩
  next => contradiction

theorem pairs_info {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (selected : p ∈ pairs rows columns a) :
    p.row < rows ∧ p.left < columns ∧ p.right < columns ∧ p.left ≠ p.right ∧
      a.entry p.row p.left = two ∧ a.entry p.row p.right = two := by
  obtain ⟨i, mem, hi⟩ := List.mem_filterMap.mp selected
  obtain ⟨rfl, hl, hr, distinct, left, right⟩ := rowPair_info hi
  exact ⟨List.mem_range.mp mem, hl, hr, distinct, left, right⟩

theorem pair_column_lt {a : PayoffMatrix} {rows columns : Nat} {p : Pair}
    (hp : p ∈ pairs rows columns a) (side : Bool) : p.column side < columns := by
  cases side
  · exact (pairs_info hp).2.1
  · exact (pairs_info hp).2.2.1

theorem mem_untouchedColumns {selected : List Pair} {columns j : Nat} :
    j ∈ untouchedColumns selected columns ↔ j < columns ∧ ∀ p ∈ selected, ∀ side, p.column side ≠ j := by
  simp only [untouchedColumns, List.mem_filter, List.mem_range, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.mem_flatMap, not_exists, not_and]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  simp [Pair.column, Bool.forall_bool, eq_comm]

theorem originalColumn_cases {selected : List Pair} {columns j : Nat} (hj : j < columns) :
    j ∈ untouchedColumns selected columns ∨ ∃ p ∈ selected, ∃ side, p.column side = j := by
  classical
  by_cases rep : ∃ p ∈ selected, ∃ side, p.column side = j
  · exact .inr rep
  · exact .inl (mem_untouchedColumns.mpr ⟨hj, fun p hp side same => rep ⟨p, hp, side, same⟩⟩)

theorem pairs_eq_of_row_eq {a : PayoffMatrix} {rows columns : Nat} {p q : Pair}
    (hp : p ∈ pairs rows columns a) (hq : q ∈ pairs rows columns a) (same : p.row = q.row) : p = q := by
  obtain ⟨i, _, ip⟩ := List.mem_filterMap.mp hp
  obtain ⟨j, _, jq⟩ := List.mem_filterMap.mp hq
  have eq := (rowPair_info ip).1.symm.trans (same.trans (rowPair_info jq).1)
  subst j
  exact Option.some.inj (ip.symm.trans jq)

theorem pairs_nodup (rows columns : Nat) (a : PayoffMatrix) : (pairs rows columns a).Nodup := by
  apply List.Nodup.filterMap _ List.nodup_range
  intro i j p hi hj
  have ip := (rowPair_info (Option.mem_def.mp hi)).1
  have jq := (rowPair_info (Option.mem_def.mp hj)).1
  exact ip.symm.trans jq

theorem pairs_eq_of_column_eq {a : PayoffMatrix} {rows columns : Nat} {p q : Pair} {l r : Bool}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (hp : p ∈ pairs rows columns a) (hq : q ∈ pairs rows columns a)
    (same : p.column l = q.column r) : p = q := by
  obtain ⟨prow, pl, pr, _, p2l, p2r⟩ := pairs_info hp
  obtain ⟨qrow, _, _, _, q2l, q2r⟩ := pairs_info hq
  have col : p.column l < columns := by cases l <;> assumption
  have valP : a.entry p.row (p.column l) = two := by cases l <;> assumption
  have valQ : a.entry q.row (q.column r) = two := by cases r <;> assumption
  rw [← same] at valQ
  exact pairs_eq_of_row_eq hp hq ((two_row_unique (shape _ col) prow valP q.row qrow).mp valQ).symm

private theorem row_count_twos {line : List Rational} (shape : BimatrixStageTwo.RowShape line) :
    line.countP (· == two) ≤ 2 := by
  rcases shape with ⟨values, _⟩ | ⟨_, count, _⟩ | ⟨_, count⟩
  · have zero : line.countP (· == two) = 0 := List.countP_eq_zero.mpr (by
      intro q hq
      rcases values q hq with eq | eq
      · simp [eq, show (Rational.zero == two) = false by decide]
      · simp [eq, show (Rational.one == two) = false by decide])
    omega
  · omega
  · have bound : line.countP (· == two) ≤ ReBimatrix.nonzeroCount line := by
      apply List.countP_mono_left
      intro q _ eq
      rw [beq_iff_eq.mp eq]
      decide
    omega

theorem pairs_cover_row {a : PayoffMatrix} {rows columns i j k : Nat}
    (shape : BimatrixStageTwo.RowShape ((List.range columns).map (a.entry i)))
    (hi : i < rows) (hj : j < columns) (hk : k < columns) (distinct : j ≠ k)
    (left : a.entry i j = two) (right : a.entry i k = two) :
    ∃ p ∈ pairs rows columns a, p.row = i := by
  let found := (List.range columns).filter (fun c => a.entry i c == two)
  have upper : found.length ≤ 2 := by
    simpa only [found, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def] using
      row_count_twos shape
  have jMem : j ∈ found := List.mem_filter.mpr ⟨List.mem_range.mpr hj, beq_iff_eq.mpr left⟩
  have kMem : k ∈ found := List.mem_filter.mpr ⟨List.mem_range.mpr hk, beq_iff_eq.mpr right⟩
  have lower : 2 ≤ found.length :=
    (show [j, k].Nodup by simp [distinct]).length_le_of_subset (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact jMem
      · obtain rfl := List.mem_singleton.mp hx
        exact kMem)
  obtain ⟨l, r, eq⟩ := List.length_eq_two.mp (show found.length = 2 by omega)
  refine ⟨⟨i, l, r⟩, List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩, rfl⟩
  simp only [rowPair, ← show found = (List.range columns).filter (fun c => a.entry i c == two) from rfl, eq]

theorem columnPartition_perm {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j)) :
    let selected := pairs rows columns a
    ((selected.flatMap fun p => [p.left, p.right]) ++ untouchedColumns selected columns).Perm (List.range columns) := by
  let selected := pairs rows columns a
  let replaced := selected.flatMap fun p => [p.left, p.right]
  let untouched := untouchedColumns selected columns
  have repMem : ∀ j ∈ replaced, j < columns := by
    intro j hj
    obtain ⟨p, hp, hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨_, pl, pr, _, _, _⟩ := pairs_info hp
    rcases List.mem_cons.mp hj with rfl | hj
    · exact pl
    · obtain rfl := List.mem_singleton.mp hj
      exact pr
  have repNodup : replaced.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun p hp => by simpa using (pairs_info hp).2.2.2.1, ?_⟩
    apply List.pairwise_iff_forall_sublist.mpr
    intro p q pq x xp xq
    have hp : p ∈ selected := pq.subset (by simp)
    have hq : q ∈ selected := pq.subset (by simp)
    have different : p ≠ q := by simpa using (pairs_nodup rows columns a).sublist pq
    have select {p : Pair} (h : x ∈ [p.left, p.right]) : ∃ bit, p.column bit = x := by
      rcases List.mem_cons.mp h with eq | h
      · exact ⟨false, eq.symm⟩
      · exact ⟨true, (List.mem_singleton.mp h).symm⟩
    obtain ⟨l, el⟩ := select xp
    obtain ⟨r, er⟩ := select xq
    exact different (pairs_eq_of_column_eq shape hp hq (el.trans er.symm))
  have unMem (j : Nat) : j ∈ untouched ↔ j < columns ∧ j ∉ replaced := by
    simp [untouched, untouchedColumns, replaced]
  have unNodup : untouched.Nodup := List.nodup_range.filter _
  have disjoint : List.Disjoint replaced untouched :=
    fun j hj hu => ((unMem j).mp hu).2 hj
  change (replaced ++ untouched).Perm (List.range columns)
  apply (List.perm_ext_iff_of_nodup (repNodup.append unNodup disjoint) List.nodup_range).mpr
  intro j
  rw [List.mem_append, unMem, List.mem_range]
  exact ⟨fun h => h.elim (repMem j) And.left,
    fun h => if has : j ∈ replaced then Or.inl has else Or.inr ⟨h, has⟩⟩

theorem untouchedColumns_length {a : PayoffMatrix} {rows columns : Nat}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j)) :
    2 * (pairs rows columns a).length + (untouchedColumns (pairs rows columns a) columns).length = columns := by
  simpa [List.length_flatMap, Nat.mul_comm] using (columnPartition_perm shape).length_eq

/-- A dual pass adds four rows and three columns per selected pair. -/
theorem simulate_actionCount (rows columns : List Unit) (a b : PayoffMatrix)
    (shape : ∀ j < columns.length,
      BimatrixStageTwo.ColumnShape ((List.range rows.length).map fun i => a.entry i j)) :
    let k := (pairs rows.length columns.length a).length
    (simulate rows columns a b).actionCount 0 = rows.length + 4 * k ∧
    (simulate rows columns a b).actionCount 1 = columns.length + 3 * k := by
  dsimp only
  have sum := untouchedColumns_length shape
  unfold simulate Game.actionCount
  change (List.map _ (rowActions _ _)).length = _ ∧ (List.map _ (columnActions _ _)).length = _
  rw [List.length_map, rowActions_length, List.length_map, columnActions_length]
  omega

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
