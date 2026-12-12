import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Layout

/-!
# Positions of the actions used by type-one recovery

Each gadget has a fixed-width block, and the original actions follow
all gadget blocks. These equations relate the coordinates read by the
recovery function to the action labels in the payoff matrix.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

private theorem fixedBlocks_length {α β : Type} (xs : List α) (block : α → List β) (width : Nat)
    (length : ∀ a, (block a).length = width) : (xs.flatMap block).length = width * xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, length, ih, Nat.mul_succ, Nat.add_comm]

private theorem fixedBlocks_getElem? {α β : Type} (xs : List α) (block : α → List β) (width : Nat)
    (length : ∀ a, (block a).length = width) {i j : Nat} {a : α}
    (read : xs[i]? = some a) (inside : j < width) :
    (xs.flatMap block)[width * i + j]? = (block a)[j]? := by
  induction xs generalizing i with
  | nil => simp at read
  | cons head tail ih =>
    cases i with
    | zero =>
      have same : head = a := Option.some.inj read
      subst head
      rw [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem?_append_left]
      simpa only [length] using inside
    | succ i =>
      have rest : tail[i]? = some a := read
      have bound : (block head).length ≤ width * (i + 1) + j := by rw [length, Nat.mul_succ]; omega
      rw [List.flatMap_cons, List.getElem?_append_right bound, length, Nat.mul_succ,
        show width * i + width + j - width = width * i + j by omega]
      exact ih rest

theorem rowActions_gadget (selected : List Nat) (rows : List Unit) {k j : Nat}
    (read : selected[k]? = some j) (bit : Bool) :
    (rowActions selected rows)[2 * k + bit.toNat]? = some (.gadget j bit) := by
  let block := fun j => [RowAction.gadget j false, .gadget j true]
  have kInside := (List.getElem?_eq_some_iff.mp read).choose
  have bitInside : bit.toNat < 2 := by cases bit <;> decide
  have length (a : Nat) : (block a).length = 2 := rfl
  have bound : 2 * k + bit.toNat < (selected.flatMap block).length := by
    rw [fixedBlocks_length _ _ _ length]
    omega
  change ((selected.flatMap block) ++ _)[2 * k + bit.toNat]? = _
  rw [List.getElem?_append_left bound, fixedBlocks_getElem? _ _ _ length read bitInside]
  cases bit <;> rfl

theorem rowActions_original (selected : List Nat) (rows : List Unit) (i : Nat) (inside : i < rows.length) :
    (rowActions selected rows)[2 * selected.length + i]? = some (.original i) := by
  let block := fun j => [RowAction.gadget j false, .gadget j true]
  have length : (selected.flatMap block).length = 2 * selected.length :=
    fixedBlocks_length _ _ _ (fun _ => rfl)
  have bound : (selected.flatMap block).length ≤ 2 * selected.length + i := by omega
  change ((selected.flatMap block) ++ (List.range rows.length).map RowAction.original)[2 * selected.length + i]? = _
  rw [List.getElem?_append_right bound, length, show 2 * selected.length + i - 2 * selected.length = i by omega,
    List.getElem?_map, List.getElem?_range inside, Option.map_some]

theorem columnActions_gadget (selected untouched : List Nat) {k j : Nat}
    (read : selected[k]? = some j) :
    (columnActions selected untouched)[3 * k]? = some (.first j) ∧
      (columnActions selected untouched)[3 * k + 1]? = some (.second j) ∧
      (columnActions selected untouched)[3 * k + 2]? = some (.trigger j) := by
  let block := fun j => [ColumnAction.first j, .second j, .trigger j]
  have length (a : Nat) : (block a).length = 3 := rfl
  have kInside := (List.getElem?_eq_some_iff.mp read).choose
  have get (d : Nat) (inside : d < 3) :
      (columnActions selected untouched)[3 * k + d]? = (block j)[d]? := by
    have bound : 3 * k + d < (selected.flatMap block).length := by
      rw [fixedBlocks_length _ _ _ length]
      omega
    change ((selected.flatMap block) ++ _)[3 * k + d]? = _
    rw [List.getElem?_append_left bound, fixedBlocks_getElem? _ _ _ length read inside]
  exact ⟨get 0 (by decide), get 1 (by decide), get 2 (by decide)⟩

theorem columnActions_original (selected untouched : List Nat) {k j : Nat} (read : untouched[k]? = some j) :
    (columnActions selected untouched)[3 * selected.length + k]? = some (.original j) := by
  let block := fun j => [ColumnAction.first j, .second j, .trigger j]
  have length : (selected.flatMap block).length = 3 * selected.length :=
    fixedBlocks_length _ _ _ (fun _ => rfl)
  have bound : (selected.flatMap block).length ≤ 3 * selected.length + k := by omega
  change ((selected.flatMap block) ++ untouched.map ColumnAction.original)[3 * selected.length + k]? = _
  rw [List.getElem?_append_right bound, length, show 3 * selected.length + k - 3 * selected.length = k by omega,
    List.getElem?_map, read, Option.map_some]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
