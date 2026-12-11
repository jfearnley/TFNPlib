import TFNP.Reductions.TypeOneColumnSimulation.Construction

/-!
# Layout of a type-one simulation

The partition is stable within each group. Its two pieces cover all
original columns, and every selected column contributes two extra
actions to each player. The payoff equations are stated using the
action labels so they apply independently of the numerical positions.
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four)

theorem selectedColumn_iff (level : Level) (m : PayoffMatrix) (j : Nat) :
    selectedColumn level m j = true ↔ ∃ i < m.length, m.entry i j = level.large := by
  unfold selectedColumn
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, member, eq⟩
    obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
    have hi := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨i, hi, by simpa only [PayoffMatrix.entry, read, Option.getD_some] using eq⟩
  · rintro ⟨i, hi, eq⟩
    refine ⟨m[i], List.getElem_mem hi, ?_⟩
    simpa only [PayoffMatrix.entry, List.getElem?_eq_getElem hi, Option.getD_some] using eq

theorem partition_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.partition p).1.length + (xs.partition p).2.length = xs.length := by
  simp only [List.partition_eq_filter_filter]
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases h : p a <;> simp [Function.comp_def, h] at ih ⊢ <;> omega

theorem rowActions_length (selected : List Nat) (rows : List Unit) :
    (rowActions selected rows).length = 2 * selected.length + rows.length := by
  have h : (selected.flatMap fun j => [RowAction.gadget j false, .gadget j true]).length =
      2 * selected.length := by
    induction selected with
    | nil => rfl
    | cons j rest ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  simp only [rowActions, List.length_append, List.length_map, List.length_range, h]

theorem columnActions_length (selected untouched : List Nat) :
    (columnActions selected untouched).length = 3 * selected.length + untouched.length := by
  have h : (selected.flatMap fun j => [ColumnAction.first j, .second j, .trigger j]).length =
      3 * selected.length := by
    induction selected with
    | nil => rfl
    | cons j rest ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  simp only [columnActions, List.length_append, List.length_map, h]

theorem simulate_actionCount (level : Level) (rows columns : List Unit) (a b : PayoffMatrix) :
    let k := ((List.range columns.length).partition (selectedColumn level a)).1.length
    (simulate level rows columns a b).actionCount 0 = rows.length + 2 * k ∧
    (simulate level rows columns a b).actionCount 1 = columns.length + 2 * k := by
  dsimp only
  have sum := partition_length (List.range columns.length) (selectedColumn level a)
  rw [List.length_range] at sum
  unfold simulate Game.actionCount
  change (List.map _ (rowActions _ _)).length = _ ∧ (List.map _ (columnActions _ _)).length = _
  rw [List.length_map, rowActions_length, List.length_map, columnActions_length]
  omega

theorem table_entry {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (i j : Nat) (hi : i < rs.length) (hj : j < cs.length) :
    PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i j = f rs[i] cs[j] := by
  simp only [PayoffMatrix.entry, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

theorem table_row {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (i : Nat) (hi : i < rs.length) :
    ((List.range cs.length).map (PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i)) =
      cs.map (f rs[i]) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    have h : j < cs.length := by simpa only [List.length_map, List.length_range] using hj
    simp only [List.getElem_map, List.getElem_range, table_entry _ _ _ i j hi h]

theorem table_column {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (j : Nat) (hj : j < cs.length) :
    ((List.range rs.length).map fun i => PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i j) =
      rs.map (fun r => f r cs[j]) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < rs.length := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, table_entry _ _ _ i j h hj]

private theorem zero_valid : Rational.zero.valid = true := by
  simp [Rational.valid_iff, Rational.zero]

private theorem entry_valid (m : PayoffMatrix) (r c : Nat) (valid : m.valid r c = true)
    (i j : Nat) : (m.entry i j).valid = true := by
  simp only [PayoffMatrix.valid, Bool.and_eq_true, List.all_eq_true] at valid
  unfold PayoffMatrix.entry
  cases row : m[i]? with
  | none => simpa only [Option.getD_none, List.getElem?_nil] using zero_valid
  | some xs =>
    simp only [Option.getD_some]
    cases val : xs[j]? with
    | none => simpa only [Option.getD_none] using zero_valid
    | some q =>
      exact (valid.2 xs (List.mem_of_getElem? row)).2 q (List.mem_of_getElem? val)

private theorem leftPayoff_valid (level : Level) (m : PayoffMatrix) (r c : Nat) (valid : m.valid r c = true)
    (i : RowAction) (j : ColumnAction) : (leftPayoff level m i j).valid = true := by
  cases i <;> cases j <;> simp only [leftPayoff, encodingPart, Bool.false_eq_true, ite_false, ite_true]
  all_goals first
    | exact entry_valid _ _ _ valid _ _
    | exact zero_valid
    | (cases level <;> repeat' split <;>
        simp_all [Level.half, two, four, Rational.zero, Rational.one, Rational.valid_iff])

private theorem rightPayoff_valid (m : PayoffMatrix) (r c : Nat) (valid : m.valid r c = true)
    (j : ColumnAction) (i : RowAction) : (rightPayoff m j i).valid = true := by
  cases j <;> cases i <;> simp only [rightPayoff]
  all_goals first
    | exact entry_valid _ _ _ valid _ _
    | exact zero_valid
    | (repeat' split <;> simp_all [Rational.zero, Rational.one, Rational.valid_iff])

private theorem table_valid {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (valid : ∀ i j, (f i j).valid = true) :
    PayoffMatrix.valid (rs.map fun r => cs.map (f r)) rs.length cs.length = true := by
  simp only [PayoffMatrix.valid, List.length_map, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro row hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simp only [List.length_map, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro q hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact valid i j

theorem simulate_valid (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (r : 0 < rows.length) (c : 0 < columns.length)
    (ha : a.valid rows.length columns.length = true) (hb : b.valid columns.length rows.length = true) :
    (simulate level rows columns a b).valid = true := by
  let parts := (List.range columns.length).partition (selectedColumn level a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  have validA := table_valid rs cs (leftPayoff level a) (leftPayoff_valid _ _ _ _ ha)
  have validB := table_valid cs rs (rightPayoff b) (rightPayoff_valid _ _ _ hb)
  have sizes : 0 < rs.length ∧ 0 < cs.length := by
    have ⟨h₀, h₁⟩ := simulate_actionCount level rows columns a b
    change (rs.map fun _ => ()).length = _ at h₀
    change (cs.map fun _ => ()).length = _ at h₁
    rw [List.length_map] at h₀ h₁
    omega
  have goal : (⟨[rs.map fun _ => (), cs.map fun _ => ()],
      [⟨0, 1, rs.map fun i => cs.map (leftPayoff level a i),
        cs.map fun j => rs.map (rightPayoff b j)⟩]⟩ : Game).valid = true := by
    simp [Game.valid, Edge.valid, Game.actionCount, sizes.1, sizes.2, validA, validB]
  exact goal

end TFNP.TypeOneColumnSimulation
