import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoShape

/-!
# Preservation of stage-two shape by a passive simulation

An old row is stored at its trigger if selected, with its old payoffs
against the old opposing actions. This relocation is injective. The
new gadget rows and columns each contain one unit payoff, so the
paired columns keep their unique ones at distinct rows.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open ReBimatrix (SmallPayoff)

private def passiveRowAction (selected : List Nat) (i : Nat) : ColumnAction :=
  if i ∈ selected then .trigger i else .original i

private theorem passiveRowAction_injective (selected : List Nat) :
    Function.Injective (passiveRowAction selected) := by
  intro i j eq
  by_cases hi : i ∈ selected <;> by_cases hj : j ∈ selected <;>
    simp [passiveRowAction, hi, hj] at eq <;> exact eq

private theorem passiveRowAction_mem (level : Level) (a : PayoffMatrix) (n : Nat)
    {i : Nat} (hi : i < n) :
    let parts := (List.range n).partition (selectedColumn level a)
    passiveRowAction parts.1 i ∈ columnActions parts.1 parts.2 := by
  let parts := (List.range n).partition (selectedColumn level a)
  cases h : selectedColumn level a i
  · have absent : i ∉ parts.1 := fun member =>
      Bool.noConfusion ((partition_selected.mp member).2.symm.trans h)
    have mem : i ∈ parts.2 := partition_untouched.mpr ⟨hi, h⟩
    change passiveRowAction parts.1 i ∈ columnActions parts.1 parts.2
    rw [passiveRowAction, ite_eq_right absent]
    exact originalColumn_mem parts.1 parts.2 mem
  · have mem : i ∈ parts.1 := partition_selected.mpr ⟨hi, h⟩
    change passiveRowAction parts.1 i ∈ columnActions parts.1 parts.2
    rw [passiveRowAction, ite_eq_left mem]
    exact (gadgetColumns_mem parts.1 parts.2 mem).2.2

private theorem passive_two_source (level : Level) (rows : List Unit) (a b : PayoffMatrix) {n : Nat}
    (size : rows.length = n) {r : ColumnAction} {c : RowAction}
    (hr : r ∈ columnActions ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2)
    (hc : c ∈ rowActions ((List.range n).partition (selectedColumn level a)).1 rows)
    (value : rightPayoff b r c = two) :
    let selected := ((List.range n).partition (selectedColumn level a)).1
    ∃ i < n, ∃ j < n, r = passiveRowAction selected i ∧ c = .original j ∧ b.entry i j = two := by
  let parts := (List.range n).partition (selectedColumn level a)
  have ri := (columnAction_mem_iff parts.1 parts.2 r).mp hr
  have ci := (rowAction_mem_iff parts.1 rows c).mp hc
  cases r with
  | first i =>
    cases c <;> simp [rightPayoff, two, Rational.zero, Rational.one] at value
    split at value <;> cases value
  | second i =>
    cases c <;> simp [rightPayoff, two, Rational.zero, Rational.one] at value
    split at value <;> cases value
  | trigger i =>
    cases c with
    | gadget j bit => exact ((by decide : Rational.zero ≠ two) value).elim
    | original j =>
      exact ⟨i, (partition_selected.mp ri).1, j, size ▸ ci,
        by
          change ColumnAction.trigger i = passiveRowAction parts.1 i
          rw [passiveRowAction, ite_eq_left ri],
        rfl, value⟩
  | original i =>
    cases c with
    | gadget j bit => exact ((by decide : Rational.zero ≠ two) value).elim
    | original j =>
      have absent : i ∉ parts.1 := fun member =>
        Bool.noConfusion ((partition_selected.mp member).2.symm.trans (partition_untouched.mp ri).2)
      exact ⟨i, (partition_untouched.mp ri).1, j, size ▸ ci,
        by
          change ColumnAction.original i = passiveRowAction parts.1 i
          rw [passiveRowAction, ite_eq_right absent],
        rfl, value⟩

private theorem passive_one (level : Level) (a b : PayoffMatrix) {n i j : Nat}
    (unique : ∀ t < n, b.entry t j = Rational.one ↔ t = i)
    {r : ColumnAction}
    (hr : r ∈ columnActions ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2) :
    let selected := ((List.range n).partition (selectedColumn level a)).1
    rightPayoff b r (.original j) = Rational.one ↔ r = passiveRowAction selected i := by
  let parts := (List.range n).partition (selectedColumn level a)
  have member := (columnAction_mem_iff parts.1 parts.2 r).mp hr
  change rightPayoff b r (.original j) = Rational.one ↔ r = passiveRowAction parts.1 i
  cases r with
  | first k =>
    by_cases hi : i ∈ parts.1 <;> simp [rightPayoff, passiveRowAction, hi, Rational.zero, Rational.one]
  | second k =>
    by_cases hi : i ∈ parts.1 <;> simp [rightPayoff, passiveRowAction, hi, Rational.zero, Rational.one]
  | trigger k =>
    rw [rightPayoff, unique k (partition_selected.mp member).1,
      show ColumnAction.trigger k = passiveRowAction parts.1 k by simp only [passiveRowAction, ite_eq_left member]]
    exact (passiveRowAction_injective parts.1).eq_iff.symm
  | original k =>
    have absent : k ∉ parts.1 := fun picked =>
      Bool.noConfusion ((partition_selected.mp picked).2.symm.trans (partition_untouched.mp member).2)
    rw [rightPayoff, unique k (partition_untouched.mp member).1,
      show ColumnAction.original k = passiveRowAction parts.1 k by simp only [passiveRowAction, ite_eq_right absent]]
    exact (passiveRowAction_injective parts.1).eq_iff.symm

theorem passive_stageTwo (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (valid : b.valid columns.length rows.length = true)
    (shape : BimatrixStageTwo.CoveredMatrix columns.length b) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    BimatrixStageTwo.CoveredMatrix cs.length (cs.map fun j => rs.map (rightPayoff b j)) := by
  let parts := (List.range columns.length).partition (selectedColumn level a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have square : cs.length = rs.length := (square_actions level rows columns a size).symm
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have hu : parts.2.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have rowOne : BimatrixStageTwo.RowShape [Rational.one] := Or.inl ⟨by simp [ZeroOrOne], by decide⟩
  have colOne : BimatrixStageTwo.ColumnShape [Rational.one] :=
    ⟨by simp [SmallPayoff], by decide, by decide⟩
  obtain ⟨rShape, cShape⟩ := passive_shapes level rows columns a b size valid _ _
    rowOne colOne SameNonzero.stageTwoRow SameNonzero.stageTwoColumn shape.1 shape.2.1
  refine ⟨rShape, cShape, ?_, table_covered cs rs _ square (right_coverage (level := level) (a := a) shape.2.2.2 rows size)⟩
  apply table_pairedTwos cs rs (rightPayoff b) square (columnActions_nodup _ _ hs hu) (rowActions_nodup _ _ hs)
  intro r hr j hj k hk different vj vk
  obtain ⟨i, hi, j', hj', rEq, cEq, valj⟩ := passive_two_source level rows a b size hr hj vj
  obtain ⟨i', _, k', hk', rEq', cEq', valk⟩ := passive_two_source level rows a b size hr hk vk
  have eq := (passiveRowAction_injective parts.1) (rEq.symm.trans rEq')
  subst i'
  subst j
  subst k
  have hDiff : j' ≠ k' := fun eq => different (congrArg RowAction.original eq)
  obtain ⟨r', hr', s', hs', distinct, left, right⟩ := shape.2.2.1 i hi j' hj' k' hk' hDiff valj valk
  exact ⟨passiveRowAction parts.1 r', passiveRowAction_mem level a _ hr',
    passiveRowAction parts.1 s', passiveRowAction_mem level a _ hs',
    fun eq => distinct (passiveRowAction_injective parts.1 eq),
    fun _ ht => passive_one level a b left ht,
    fun _ ht => passive_one level a b right ht⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
