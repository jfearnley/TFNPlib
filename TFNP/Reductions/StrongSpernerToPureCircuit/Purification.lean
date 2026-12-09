import TFNP.Problems.PureCircuit

/-!
# Purification trees

A tree satisfying its PURIFY gates copies a pure root to all its
leaves. An indeterminate root can leave at most one indeterminate leaf.

## References

This is the binary tree argument in Lemma 3.2 of Deligkas, Fearnley,
Hollender and Melissourgos,
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

inductive PurificationTree where
  | leaf (value : Value)
  | fork (value : Value) (left right : PurificationTree)
  deriving Repr

namespace PurificationTree

def value : PurificationTree → Value
  | .leaf b | .fork b _ _ => b

def leaves : PurificationTree → List Value
  | .leaf b => [b]
  | .fork _ l r => l.leaves ++ r.leaves

def checked : PurificationTree → Bool
  | .leaf _ => true
  | .fork b l r => Gate.acceptsPurify b l.value r.value && l.checked && r.checked

def impurity (b : Value) : Nat := if b == .indeterminate then 1 else 0

private theorem gate_budget (b l r : Value) (h : Gate.acceptsPurify b l r = true) :
    impurity l + impurity r ≤ impurity b := by
  revert h
  cases b <;> cases l <;> cases r <;> decide

theorem impurity_budget (tree : PurificationTree) (h : tree.checked = true) :
    tree.leaves.countP (· == .indeterminate) ≤ impurity tree.value := by
  induction tree with
  | leaf b =>
    cases b <;> decide
  | fork b l r left right =>
    simp only [checked, Bool.and_eq_true] at h
    change (l.leaves ++ r.leaves).countP (· == .indeterminate) ≤ impurity b
    rw [List.countP_append]
    exact (Nat.add_le_add (left h.1.2) (right h.2)).trans (gate_budget _ _ _ h.1.1)

private theorem gate_copies (b l r : Value) (pure : b ≠ .indeterminate)
    (correct : Gate.acceptsPurify b l r = true) : l = b ∧ r = b := by
  revert pure correct
  cases b <;> cases l <;> cases r <;> decide

theorem pure_leaves (tree : PurificationTree) (h : tree.checked = true)
    (pure : tree.value ≠ .indeterminate) :
    ∀ b ∈ tree.leaves, b = tree.value := by
  induction tree with
  | leaf b => simp [leaves, value]
  | fork b l r left right =>
    simp only [checked, Bool.and_eq_true] at h
    obtain ⟨lRoot, rRoot⟩ := gate_copies b l.value r.value pure h.1.1
    intro z hz
    rcases List.mem_append.mp hz with hl | hr
    · exact (left h.1.2 (fun impure => pure (lRoot.symm.trans impure)) _ hl).trans lRoot
    · exact (right h.2 (fun impure => pure (rRoot.symm.trans impure)) _ hr).trans rRoot

private theorem read_in_order (xs : List Value) : (List.range xs.length).map (Gate.read xs) = xs := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < xs.length
  · simp [Gate.read, List.getElem?_range h, List.getElem?_eq_getElem h]
  · have hh := Nat.le_of_not_gt h
    have hd : (List.range xs.length).length ≤ i := by simpa only [List.length_range] using hh
    simp only [List.getElem?_map, List.getElem?_eq_none hh, List.getElem?_eq_none hd, Option.map_none]

private theorem countP_or_le {α : Type} (xs : List α) (test other : α → Bool) :
    xs.countP (fun x => test x || other x) ≤ xs.countP test + xs.countP other := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases ht : test x <;> cases ho : other x <;>
      simp only [List.countP_cons, ht, ho, Bool.or_self, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] <;> omega

/-- If each row is produced by a purification tree, the number of columns
containing an indeterminate entry is at most the number of rows. -/
theorem impure_columns_le (rows : List PurificationTree) (copies : Nat)
    (width : ∀ row ∈ rows, row.leaves.length = copies)
    (correct : ∀ row ∈ rows, row.checked = true) :
    (List.range copies).countP
      (fun i => rows.any (fun t => Gate.read t.leaves i == .indeterminate)) ≤ rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have here := List.mem_cons_self (a := row) (l := rows)
    have all := congrArg (List.countP (· == .indeterminate)) (read_in_order row.leaves)
    have one : (List.range copies).countP (fun i => Gate.read row.leaves i == .indeterminate) ≤ 1 := by
      simp only [List.countP_map, width row here, Function.comp_def] at all
      rw [all]
      apply (impurity_budget row (correct row here)).trans
      cases row.value <;> decide
    have tail := ih (fun t h => width t (List.mem_cons_of_mem row h))
      (fun t h => correct t (List.mem_cons_of_mem row h))
    change (List.range copies).countP (fun i => (Gate.read row.leaves i == .indeterminate) ||
      rows.any (fun t => Gate.read t.leaves i == .indeterminate)) ≤ rows.length + 1
    exact (countP_or_le _ _ _).trans (by omega)

/-- More copies than rows guarantees a column of entirely pure values. -/
theorem exists_pure_column (rows : List PurificationTree) (copies : Nat)
    (enough : rows.length < copies) (width : ∀ row ∈ rows, row.leaves.length = copies)
    (correct : ∀ row ∈ rows, row.checked = true) :
    ∃ i < copies, ∀ t ∈ rows, Gate.read t.leaves i ≠ .indeterminate := by
  classical
  by_contra failure
  have bound := impure_columns_le rows copies width correct
  have all (i : Nat) (hi : i ∈ List.range copies) :
      rows.any (fun t => Gate.read t.leaves i == .indeterminate) = true := by
    apply List.any_eq_true.mpr
    by_contra no
    apply failure
    refine ⟨i, List.mem_range.mp hi, ?_⟩
    intro t ht eq
    exact no ⟨t, ht, by rw [eq]; decide⟩
  have length := List.countP_eq_length.mpr all
  rw [length, List.length_range] at bound
  omega

/-- Count the ones in one column of the purification trees. -/
def columnOnes (rows : List PurificationTree) (column : Nat) : Nat :=
  rows.countP (fun t => Gate.read t.leaves column == .one)

/-- The counts in two columns differ by at most the number of impure roots.
At every pure root both columns receive the same bit. -/
theorem columnOnes_close (rows : List PurificationTree) {i j : Nat}
    (width : ∀ row ∈ rows, i < row.leaves.length ∧ j < row.leaves.length)
    (correct : ∀ row ∈ rows, row.checked = true) :
    let budget := rows.countP (fun t => t.value == .indeterminate)
    columnOnes rows i ≤ columnOnes rows j + budget ∧
      columnOnes rows j ≤ columnOnes rows i + budget := by
  induction rows with
  | nil => simp [columnOnes]
  | cons row rows ih =>
    have head := List.mem_cons_self (a := row) (l := rows)
    have tail := ih (fun t ht => width t (List.mem_cons_of_mem _ ht))
      (fun t ht => correct t (List.mem_cons_of_mem _ ht))
    change columnOnes rows i ≤ columnOnes rows j + rows.countP (fun t => t.value == .indeterminate) ∧
      columnOnes rows j ≤ columnOnes rows i + rows.countP (fun t => t.value == .indeterminate) at tail
    by_cases impure : row.value = .indeterminate
    · have bit : (row.value == Value.indeterminate) = true := by
        simpa only [impure] using (show (Value.indeterminate == Value.indeterminate) = true from rfl)
      simp only [columnOnes, List.countP_cons, bit, ↓reduceIte]
      rcases tail with ⟨lower, upper⟩
      unfold columnOnes at lower upper
      split <;> split <;> omega
    · have both := width row head
      have constant (k : Nat) (hk : k < row.leaves.length) : Gate.read row.leaves k = row.value := by
        simp only [Gate.read, List.getElem?_eq_getElem hk, Option.getD_some]
        exact pure_leaves row (correct row head) impure _ (List.getElem_mem hk)
      have iValue := constant i both.1
      have jValue := constant j both.2
      have pure : (row.value == .indeterminate) = false := by
        cases h : row.value <;> simp_all <;> decide
      simp only [columnOnes, List.countP_cons, iValue, jValue, pure, Bool.false_eq_true, ↓reduceIte]
      rcases tail with ⟨lower, upper⟩
      unfold columnOnes at lower upper
      omega

end PurificationTree
end TFNP.PureCircuit
