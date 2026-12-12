import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ColumnRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.MatrixShapes

/-! # Preservation of paired twos in the passive matrix -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open TypeOneColumnSimulation (SameNonzero)

variable {rows columns : Nat} {a b : PayoffMatrix}

private def passiveOriginal (selected : List Pair) (j : Nat) : ColumnAction :=
  match probabilityColumn selected j with
  | .part p side => .trigger p side
  | c => c

private def originalColumn : ColumnAction → Option Nat
  | .trigger p side => some (p.column side)
  | .original j => some j
  | _ => none

private theorem passiveOriginal_info (shape : StageTwoMatrix rows columns a) {j : Nat} (hj : j < columns) :
    let c := passiveOriginal (pairs rows columns a) j
    c ∈ columnsFor rows columns a ∧ originalColumn c = some j ∧
      ∀ i, rightPayoff b c (.original i) = b.entry j i := by
  rcases originalColumn_cases (selected := pairs rows columns a) hj with untouched | ⟨p, hp, side, rfl⟩
  · dsimp only
    rw [passiveOriginal, probabilityColumn_untouched untouched]
    exact ⟨(columnAction_mem_iff _ _ _).mpr untouched, rfl, fun _ => rfl⟩
  · dsimp only
    rw [passiveOriginal, probabilityColumn_part shape.column hp side]
    exact ⟨trigger_mem hp side, rfl, fun _ => rfl⟩

private theorem passiveOriginal_eq (shape : StageTwoMatrix rows columns a) {i j : Nat}
    (hi : i < columns) (hj : j < columns) :
    passiveOriginal (pairs rows columns a) i = passiveOriginal (pairs rows columns a) j ↔ i = j := by
  constructor
  · intro eq
    have read := congrArg originalColumn eq
    rw [(passiveOriginal_info (b := a) shape hi).2.1, (passiveOriginal_info (b := a) shape hj).2.1] at read
    exact Option.some.inj read
  · rintro rfl
    rfl

private theorem passiveRow_cases (shape : StageTwoMatrix rows columns a) {c : ColumnAction}
    (hc : c ∈ columnsFor rows columns a) :
    (originalColumn c = none ∧ ∀ i, rightPayoff b c (.original i) = Rational.zero) ∨
      ∃ j < columns, c = passiveOriginal (pairs rows columns a) j ∧ ∀ i, rightPayoff b c (.original i) = b.entry j i := by
  have member := (columnAction_mem_iff _ _ _).mp hc
  cases c with
  | sum | part => exact .inl ⟨rfl, fun _ => rfl⟩
  | trigger p side =>
      refine .inr ⟨p.column side, pair_column_lt member side, ?_, fun _ => rfl⟩
      simp [passiveOriginal, probabilityColumn_part shape.column member side]
  | original j =>
      refine .inr ⟨j, (mem_untouchedColumns.mp member).1, ?_, fun _ => rfl⟩
      simp [passiveOriginal, probabilityColumn_untouched member]

private theorem passive_two_origin (shape : StageTwoMatrix rows columns a) {c : ColumnAction} {r : RowAction}
    (hc : c ∈ columnsFor rows columns a) (hr : r ∈ rowsFor rows columns a)
    (value : rightPayoff b c r = two) :
    ∃ j < columns, ∃ i < rows, c = passiveOriginal (pairs rows columns a) j ∧ r = .original i ∧ b.entry j i = two := by
  cases r with
  | gadget i side second =>
      cases c <;> simp only [rightPayoff] at value
      all_goals first
        | exact ((by decide : Rational.zero ≠ two) value).elim
        | (split at value <;> first
            | exact ((by decide : Rational.zero ≠ two) value).elim
            | exact ((by decide : Rational.one ≠ two) value).elim)
  | original i =>
      rcases passiveRow_cases shape hc with ⟨_, zero⟩ | ⟨j, hj, eq, payoff⟩
      · rw [zero] at value
        exact ((by decide : Rational.zero ≠ two) value).elim
      · rw [payoff] at value
        exact ⟨j, hj, i, (rowAction_mem_iff _ _ _).mp hr, eq, rfl, value⟩

private theorem passive_unique_one (shape : StageTwoMatrix rows columns a) {i j : Nat} (hj : j < columns)
    (unique : ∀ t < columns, b.entry t i = Rational.one ↔ t = j) {c : ColumnAction}
    (hc : c ∈ columnsFor rows columns a) :
    rightPayoff b c (.original i) = Rational.one ↔ c = passiveOriginal (pairs rows columns a) j := by
  rcases passiveRow_cases shape hc with ⟨gap, zero⟩ | ⟨k, hk, cEq, payoff⟩
  · have noEq : c ≠ passiveOriginal (pairs rows columns a) j := by
      intro same
      rw [same, (passiveOriginal_info (b := b) shape hj).2.1] at gap
      contradiction
    rw [zero]
    simp [noEq, show Rational.zero ≠ Rational.one by decide]
  · rw [payoff, unique k hk, cEq, passiveOriginal_eq shape hk hj]

private theorem passive_paired_labels (shape : StageTwoMatrix rows columns a) (shapeB : StageTwoMatrix columns rows b)
    {c : ColumnAction} (hc : c ∈ columnsFor rows columns a) {r s : RowAction}
    (hr : r ∈ rowsFor rows columns a) (hs : s ∈ rowsFor rows columns a) (diff : r ≠ s)
    (left : rightPayoff b c r = two) (right : rightPayoff b c s = two) :
    ∃ u ∈ columnsFor rows columns a, ∃ v ∈ columnsFor rows columns a, u ≠ v ∧
      (∀ t ∈ columnsFor rows columns a, rightPayoff b t r = Rational.one ↔ t = u) ∧
      (∀ t ∈ columnsFor rows columns a, rightPayoff b t s = Rational.one ↔ t = v) := by
  obtain ⟨i, hi, j, hj, own, rfl, leftVal⟩ := passive_two_origin shape hc hr left
  obtain ⟨i', hi', k, hk, own', rfl, rightVal⟩ := passive_two_origin shape hc hs right
  have same := (passiveOriginal_eq shape hi hi').mp (own.symm.trans own')
  subst i'
  obtain ⟨u, hu, v, hv, different, l, r⟩ := shapeB.paired i hi j hj k hk (fun eq => diff (congrArg RowAction.original eq)) leftVal rightVal
  exact ⟨passiveOriginal (pairs rows columns a) u, (passiveOriginal_info (b := b) shape hu).1,
    passiveOriginal (pairs rows columns a) v, (passiveOriginal_info (b := b) shape hv).1,
    fun eq => different ((passiveOriginal_eq shape hu hv).mp eq),
    fun _ ht => passive_unique_one shape hu l ht, fun _ ht => passive_unique_one shape hv r ht⟩

private theorem table_paired {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (rowsDistinct : rs.Nodup) (colsDistinct : cs.Nodup)
    (paired : ∀ i ∈ rs, ∀ j ∈ cs, ∀ k ∈ cs, j ≠ k → f i j = two → f i k = two →
      ∃ r ∈ rs, ∃ s ∈ rs, r ≠ s ∧
        (∀ t ∈ rs, f t j = Rational.one ↔ t = r) ∧
        (∀ t ∈ rs, f t k = Rational.one ↔ t = s)) :
    PairedTwos rs.length cs.length (rs.map fun r => cs.map (f r)) := by
  intro i hi j hj k hk different vj vk
  rw [table_entry _ _ _ _ _ hi hj] at vj
  rw [table_entry _ _ _ _ _ hi hk] at vk
  have diff : cs[j] ≠ cs[k] := fun eq => different (colsDistinct.getElem_inj.mp eq)
  obtain ⟨r, hr, s, hs, separate, left, right⟩ := paired _ (List.getElem_mem hi)
    _ (List.getElem_mem hj) _ (List.getElem_mem hk) diff vj vk
  obtain ⟨r', hr', rEq⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨s', hs', sEq⟩ := List.mem_iff_getElem.mp hs
  refine ⟨r', hr', s', hs', ?_, ?_, ?_⟩
  · intro eq
    subst s'
    exact separate (rEq.symm.trans sEq)
  · intro t ht
    rw [table_entry _ _ _ _ _ ht hj, left _ (List.getElem_mem ht), ← rEq, rowsDistinct.getElem_inj]
  · intro t ht
    rw [table_entry _ _ _ _ _ ht hk, right _ (List.getElem_mem ht), ← sEq, rowsDistinct.getElem_inj]

theorem passive_stageTwo (shape : StageTwoMatrix rows columns a) (shapeB : StageTwoMatrix columns rows b)
    (valid : b.valid columns rows = true) :
    let rs := rowsFor rows columns a
    let cs := columnsFor rows columns a
    StageTwoMatrix cs.length rs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  let rs := rowsFor rows columns a
  let cs := columnsFor rows columns a
  have one : BimatrixStageTwo.RowShape [Rational.one] := .inl ⟨by simp [ZeroOrOne], by decide⟩
  have twoUnits : BimatrixStageTwo.RowShape [Rational.one, Rational.one] := .inl ⟨by simp [ZeroOrOne], by decide⟩
  obtain ⟨r, c⟩ := passive_shapes shape valid BimatrixStageTwo.RowShape SameNonzero.stageTwoRow one twoUnits shapeB.row shapeB.column
  refine ⟨r, c, ?_, table_covered cs rs _ (passive_coverage (SourcePayoffs.ofStageTwo shape shapeB))⟩
  exact table_paired cs rs (rightPayoff b) (columnActions_nodup rows columns a) (rowActions_nodup rows columns a)
    (fun _ hc _ hr _ hs => passive_paired_labels shape shapeB hc hr hs)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
