import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Layout

/-!
# Nonzero payoffs of a type-one simulation

The original part of the passive player's matrix keeps its nonzero
payoffs up to permutation. Each of the two new own actions has a
single unit payoff against one gadget action, and each new opposing
gadget action likewise sees just one unit payoff.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

def nonzeroPayoffs (xs : List Rational) : List Rational :=
  xs.filter (·.numerator != 0)

theorem nonzeroPayoffs_perm {xs ys : List Rational} (h : xs.Perm ys) :
    (nonzeroPayoffs xs).Perm (nonzeroPayoffs ys) :=
  h.filter _

private theorem flatMap_only {α : Type} {xs : List Nat} {j : Nat} (f : Nat → List α)
    (unique : xs.Nodup) (member : j ∈ xs) (other : ∀ k, k ≠ j → f k = []) :
    xs.flatMap f = f j := by
  induction xs with
  | nil => simp at member
  | cons k rest ih =>
    have ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · rw [List.flatMap_cons, List.flatMap_eq_nil_iff.mpr
        (fun i hi => other i (fun eq => absent (eq ▸ hi))), List.append_nil]
    · rw [List.flatMap_cons, other k (fun eq => absent (eq.symm ▸ later)), List.nil_append, ih tail later]

theorem partition_perm {α : Type} (xs : List α) (p : α → Bool) :
    ((xs.partition p).1 ++ (xs.partition p).2).Perm xs := by
  simpa only [List.partition_eq_filter_filter, Function.comp_def] using List.filter_append_perm p xs

/-- A new row of the active player's matrix has its two gadget payoffs. -/
theorem active_gadget_row (level : Level) (m : PayoffMatrix) (selected untouched : List Nat)
    {j : Nat} (bit : Bool) (unique : selected.Nodup) (member : j ∈ selected) :
    nonzeroPayoffs ((columnActions selected untouched).map (leftPayoff level m (.gadget j bit))) =
      [if bit then Rational.one else two, Rational.one] := by
  simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  have h : selected.flatMap (fun k =>
      (([.first k, .second k, .trigger k] : List ColumnAction).map (leftPayoff level m (.gadget j bit))).filter
        (·.numerator != 0)) =
      (([.first j, .second j, .trigger j] : List ColumnAction).map (leftPayoff level m (.gadget j bit))).filter
        (·.numerator != 0) := by
    apply flatMap_only _ unique member
    intro k neq
    simp [leftPayoff, Ne.symm neq, Rational.zero]
  rw [h]
  cases bit <;> simp [leftPayoff, List.map_map, Function.comp_def, Rational.zero, Rational.one, two]

/-- An original row of the passive matrix is placed at its trigger if
selected, with zero payoffs against all gadget rows. -/
theorem passive_original_row (m : PayoffMatrix) (selected : List Nat) (rows : List Unit) (j : Nat) :
    let original := (List.range rows.length).map (m.entry j)
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff m (.original j))) =
        nonzeroPayoffs original ∧
      nonzeroPayoffs ((rowActions selected rows).map (rightPayoff m (.trigger j))) =
        nonzeroPayoffs original := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    rightPayoff, List.map_map, Function.comp_def, Rational.zero]

/-- The own actions from either gadget column have a single unit payoff
against their corresponding gadget row. -/
theorem passive_gadget_row (m : PayoffMatrix) (selected : List Nat) (rows : List Unit)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) :
    nonzeroPayoffs ((rowActions selected rows).map (rightPayoff m (.first j))) = [Rational.one] ∧
      nonzeroPayoffs ((rowActions selected rows).map (rightPayoff m (.second j))) = [Rational.one] := by
  have h (col : ColumnAction) (which : col = .first j ∨ col = .second j) :
      nonzeroPayoffs ((rowActions selected rows).map (rightPayoff m col)) = [Rational.one] := by
    simp only [rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
      List.filter_flatMap]
    have one : selected.flatMap (fun k =>
        (([.gadget k false, .gadget k true] : List RowAction).map (rightPayoff m col)).filter
          (·.numerator != 0)) =
        (([.gadget j false, .gadget j true] : List RowAction).map (rightPayoff m col)).filter
          (·.numerator != 0) := by
      apply flatMap_only _ unique member
      intro k neq
      rcases which with rfl | rfl <;> simp [rightPayoff, Ne.symm neq, Rational.zero]
    rw [one]
    rcases which with rfl | rfl <;>
      simp [rightPayoff, List.map_map, Function.comp_def, Rational.zero, Rational.one]
  exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

/-- The columns of the passive matrix over original opposing actions
retain their old payoffs, in the order given by the stable partition. -/
theorem passive_original_column (m : PayoffMatrix) (selected untouched : List Nat) (i : Nat) :
    nonzeroPayoffs ((columnActions selected untouched).map (fun j => rightPayoff m j (.original i))) =
      nonzeroPayoffs ((selected ++ untouched).map fun j => m.entry j i) := by
  simp only [columnActions, List.map_append, List.map_flatMap, nonzeroPayoffs,
    List.filter_append, List.filter_flatMap]
  rw [List.map_map]
  simp only [Function.comp_def, rightPayoff]
  congr 1
  rw [List.map_eq_flatMap (l := selected), List.filter_flatMap]
  congr 1

/-- Each added opposing gadget action introduces a column of the passive
matrix with a single unit payoff. -/
theorem passive_gadget_column (m : PayoffMatrix) (selected untouched : List Nat)
    {j : Nat} (bit : Bool) (unique : selected.Nodup) (member : j ∈ selected) :
    nonzeroPayoffs ((columnActions selected untouched).map (fun c => rightPayoff m c (.gadget j bit))) =
      [Rational.one] := by
  simp only [columnActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  have h : selected.flatMap (fun k =>
      (([.first k, .second k, .trigger k] : List ColumnAction).map
        (fun c => rightPayoff m c (.gadget j bit))).filter (·.numerator != 0)) =
      (([.first j, .second j, .trigger j] : List ColumnAction).map
        (fun c => rightPayoff m c (.gadget j bit))).filter (·.numerator != 0) := by
    apply flatMap_only _ unique member
    intro k neq
    simp [rightPayoff, neq, Rational.zero]
  rw [h]
  cases bit <;>
    simp [rightPayoff, List.map_map, Function.comp_def, Rational.zero, Rational.one]

/-- A selected active column's two gadget columns add one payoff to
the encoded original column. -/
theorem active_encoded_column (level : Level) (m : PayoffMatrix) (selected : List Nat) (rows : List Unit)
    {j : Nat} (bit : Bool) (unique : selected.Nodup) (member : j ∈ selected) :
    let col := if bit then ColumnAction.second j else ColumnAction.first j
    nonzeroPayoffs ((rowActions selected rows).map (fun r => leftPayoff level m r col)) =
      (if bit then Rational.one else two) ::
        nonzeroPayoffs ((List.range rows.length).map fun i => encodingPart level bit (m.entry i j)) := by
  dsimp only
  simp only [rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  have h : selected.flatMap (fun k =>
      (([.gadget k false, .gadget k true] : List RowAction).map
        (fun r => leftPayoff level m r (if bit then .second j else .first j))).filter (·.numerator != 0)) =
      (([.gadget j false, .gadget j true] : List RowAction).map
        (fun r => leftPayoff level m r (if bit then .second j else .first j))).filter (·.numerator != 0) := by
    apply flatMap_only _ unique member
    intro k neq
    cases bit <;> simp [leftPayoff, neq, Rational.zero]
  rw [h]
  cases bit <;> simp [leftPayoff, List.map_map, Function.comp_def, Rational.zero, Rational.one, two]

theorem active_trigger_column (level : Level) (m : PayoffMatrix) (selected : List Nat) (rows : List Unit)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) :
    nonzeroPayoffs ((rowActions selected rows).map (fun r => leftPayoff level m r (.trigger j))) =
      [Rational.one, Rational.one] := by
  simp only [rowActions, List.map_append, nonzeroPayoffs, List.filter_append, List.map_flatMap,
    List.filter_flatMap]
  have h : selected.flatMap (fun k =>
      (([.gadget k false, .gadget k true] : List RowAction).map
        (fun r => leftPayoff level m r (.trigger j))).filter (·.numerator != 0)) =
      (([.gadget j false, .gadget j true] : List RowAction).map
        (fun r => leftPayoff level m r (.trigger j))).filter (·.numerator != 0) := by
    apply flatMap_only _ unique member
    intro k neq
    simp [leftPayoff, neq, Rational.zero]
  rw [h]
  simp [leftPayoff, List.map_map, Function.comp_def, Rational.zero, Rational.one]

theorem active_untouched_column (level : Level) (m : PayoffMatrix) (selected : List Nat) (rows : List Unit)
    (j : Nat) :
    nonzeroPayoffs ((rowActions selected rows).map (fun r => leftPayoff level m r (.original j))) =
      nonzeroPayoffs ((List.range rows.length).map fun i => m.entry i j) := by
  simp [rowActions, nonzeroPayoffs, List.map_append, List.map_flatMap, List.filter_flatMap, List.filter_append,
    leftPayoff, List.map_map, Function.comp_def, Rational.zero]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
