import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Positions

/-!
# Expected payoffs of labelled type-one actions

Gadget payoffs reduce to the probabilities of the corresponding
block. Payoffs of original actions are sums over the old actions.
These equations connect the matrices in Appendix C to the
equilibrium argument in Appendix D.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

theorem rowActions_nodup (selected : List Nat) (rows : List Unit) (unique : selected.Nodup) :
    (rowActions selected rows).Nodup := by
  unfold rowActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩,
    List.nodup_range.map (fun _ _ equal => RowAction.original.inj equal), ?_⟩
  · apply unique.imp
    intro j k distinct
    apply List.disjoint_left.mpr
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> simp_all
  · intro a ha b hb equal
    subst b
    obtain ⟨j, _, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    simp at h

theorem columnActions_nodup (selected untouched : List Nat)
    (hs : selected.Nodup) (hu : untouched.Nodup) : (columnActions selected untouched).Nodup := by
  unfold columnActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩,
    hu.map (fun _ _ equal => ColumnAction.original.inj equal), ?_⟩
  · apply hs.imp
    intro j k distinct
    apply List.disjoint_left.mpr
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> simp_all
  · intro a ha b hb equal
    subst b
    obtain ⟨j, _, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    simp at h

theorem simulate_equilibrium (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (ε : Rat) (p : Nat → Nat → Rat) (mixed : (simulate level rows columns a b).MixedProfile p)
    (supported : (simulate level rows columns a b).WellSupported ε p) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    TableEquilibrium rs cs (leftPayoff level a) (rightPayoff b) ε
      (fun i => p 0 (rs.idxOf i)) (fun j => p 1 (cs.idxOf j)) := by
  dsimp only
  let parts := (List.range columns.length).partition (selectedColumn level a)
  have hs : parts.1.Nodup := by
    simpa only [parts, List.partition_eq_filter_filter] using List.nodup_range.filter (selectedColumn level a)
  have hu : parts.2.Nodup := by
    simpa only [parts, List.partition_eq_filter_filter] using List.nodup_range.filter (not ∘ selectedColumn level a)
  exact tableGame_equilibrium _ _ _ _ (rowActions_nodup _ _ hs) (columnActions_nodup _ _ hs hu) ε p mixed supported

private theorem sum_map_flatBlocks {α β : Type} (xs : List α) (g : α → List β) (f : β → Rat) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_at_label (xs : List Nat) (f : Nat → Rat) {j : Nat}
    (unique : xs.Nodup) (member : j ∈ xs) (vanishes : ∀ k ≠ j, f k = 0) :
    (xs.map f).sum = f j := by
  induction xs with
  | nil => simp at member
  | cons k rest ih =>
    have ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · rw [List.map_cons, List.sum_cons, List.sum_eq_zero (fun _ hi => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact vanishes a (fun h => absent (h ▸ ha))), add_zero]
    · rw [List.map_cons, List.sum_cons, vanishes k (fun h => absent (h.symm ▸ later)), zero_add,
        ih tail later]

theorem columnAction_mass (selected untouched : List Nat) (y : ColumnAction → Rat) :
    ((columnActions selected untouched).map y).sum =
      (selected.map (fun j => y (.first j) + y (.second j))).sum +
      (selected.map (fun j => y (.trigger j))).sum +
      (untouched.map (fun j => y (.original j))).sum := by
  simp [columnActions, List.sum_append, sum_map_flatBlocks, List.map_map, Function.comp_def, ← List.sum_map_add,
    add_assoc]

theorem gadget_rowPayoff (level : Level) (a : PayoffMatrix) (selected untouched : List Nat) (y : ColumnAction → Rat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) (bit : Bool) :
    tablePayoff (columnActions selected untouched) y (leftPayoff level a (.gadget j bit)) =
      (if bit then y (.second j) else 2 * y (.first j)) + y (.trigger j) := by
  unfold tablePayoff columnActions
  rw [List.map_append, List.sum_append, sum_map_flatBlocks]
  have h (k : Nat) (neq : k ≠ j) :
      (([.first k, .second k, .trigger k] : List ColumnAction).map
        (fun d => y d * (leftPayoff level a (.gadget j bit) d).toRat)).sum = 0 := by
    simp [leftPayoff, Ne.symm neq]
  rw [sum_at_label _ _ unique member h]
  have tw : two.toRat = 2 := by norm_num [two, Rational.toRat_eq_div]
  cases bit <;> simp [leftPayoff, tw, List.map_map, Function.comp_def, mul_comm]

theorem gadget_columnPayoff (b : PayoffMatrix) (selected : List Nat) (rows : List Unit) (x : RowAction → Rat)
    {j : Nat} (unique : selected.Nodup) (member : j ∈ selected) :
    tablePayoff (rowActions selected rows) x (rightPayoff b (.first j)) = x (.gadget j true) ∧
    tablePayoff (rowActions selected rows) x (rightPayoff b (.second j)) = x (.gadget j false) := by
  have h (col : ColumnAction) (which : col = .first j ∨ col = .second j) :
      tablePayoff (rowActions selected rows) x (rightPayoff b col) =
        x (.gadget j (decide (col = .first j))) := by
    unfold tablePayoff rowActions
    rw [List.map_append, List.sum_append, sum_map_flatBlocks]
    have alone (k : Nat) (neq : k ≠ j) :
        (([.gadget k false, .gadget k true] : List RowAction).map
          (fun r => x r * (rightPayoff b col r).toRat)).sum = 0 := by
      rcases which with rfl | rfl <;> simp [rightPayoff, Ne.symm neq]
    rw [sum_at_label _ _ unique member alone]
    rcases which with rfl | rfl <;> simp [rightPayoff, List.map_map, Function.comp_def]
  exact ⟨by simpa using h _ (.inl rfl), by simpa using h _ (.inr rfl)⟩

theorem encoded_columnPayoff (b : PayoffMatrix) (selected : List Nat) (rows : List Unit) (x : RowAction → Rat)
    (j : Nat) :
    let v := ((List.range rows.length).map (fun i => x (.original i) * (b.entry j i).toRat)).sum
    tablePayoff (rowActions selected rows) x (rightPayoff b (.trigger j)) = v ∧
    tablePayoff (rowActions selected rows) x (rightPayoff b (.original j)) = v := by
  simp [tablePayoff, rowActions, rightPayoff, sum_map_flatBlocks, List.sum_append, List.map_map, Function.comp_def]

theorem original_rowPayoff (level : Level) (a : PayoffMatrix) (selected untouched : List Nat)
    (y : ColumnAction → Rat) (i : Nat) :
    tablePayoff (columnActions selected untouched) y (leftPayoff level a (.original i)) =
      (selected.map (fun j =>
        y (.first j) * (encodingPart level false (a.entry i j)).toRat +
          y (.second j) * (encodingPart level true (a.entry i j)).toRat)).sum +
      (untouched.map (fun j => y (.original j) * (a.entry i j).toRat)).sum := by
  simp [tablePayoff, columnActions, leftPayoff, sum_map_flatBlocks, List.sum_append, List.map_map, Function.comp_def]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
