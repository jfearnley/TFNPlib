import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Construction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Layout
import TFNP.Data.Polymatrix.BimatrixTable

/-! # Dimensions, validity, and action labels of the type-two simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two)
open TypeOneColumnSimulation (entry_valid table_valid partition_length)

theorem selectedColumn_iff (m : PayoffMatrix) (j : Nat) :
    selectedColumn m j = true ↔ ∃ i < m.length, m.entry i j = two := by
  simp only [selectedColumn, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, member, eq⟩
    obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
    have hi := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨i, hi, by simpa only [PayoffMatrix.entry, read, Option.getD_some] using eq⟩
  · rintro ⟨i, hi, eq⟩
    refine ⟨m[i], List.getElem_mem hi, ?_⟩
    simpa only [PayoffMatrix.entry, List.getElem?_eq_getElem hi, Option.getD_some] using eq

theorem hasTwoOnes_iff (m : PayoffMatrix) (j : Nat) :
    hasTwoOnes m j = true ↔ 2 ≤ m.countP (fun r => r[j]?.getD Rational.zero == Rational.one) := by
  induction m with
  | nil => simp [hasTwoOnes]
  | cons r rest ih =>
      simp only [hasTwoOnes, List.countP_cons]
      split
      · rw [List.any_eq_true, ← List.countP_pos_iff]
        omega
      · simpa using ih

theorem rowAction_mem_iff (selected : List Nat) (rows : Nat) (r : RowAction) :
    r ∈ rowActions selected rows ↔ match r with
    | .gadget j _ => j ∈ selected
    | .original i => i < rows := by
  cases r with
  | gadget j slot => cases slot <;> simp [rowActions, List.mem_flatMap]
  | original i => simp [rowActions, List.mem_flatMap]

theorem columnAction_mem_iff (selected untouched : List Nat) (c : ColumnAction) :
    c ∈ columnActions selected untouched ↔ match c with
    | .copy j _ | .trigger j => j ∈ selected
    | .original j => j ∈ untouched := by
  cases c with
  | copy j slot => cases slot <;> simp [columnActions, List.mem_flatMap]
  | trigger j | original j => simp [columnActions, List.mem_flatMap]

theorem simulate_actionCount (rows columns : List Unit) (a b : PayoffMatrix) :
    let k := ((List.range columns.length).partition (selectedColumn a)).1.length
    (simulate rows columns a b).actionCount 0 = rows.length + 3 * k ∧
      (simulate rows columns a b).actionCount 1 = columns.length + 3 * k := by
  dsimp only
  have sum := partition_length (List.range columns.length) (selectedColumn a)
  rw [List.length_range] at sum
  unfold simulate Game.actionCount
  change (List.map _ (rowActions _ _)).length = _ ∧ (List.map _ (columnActions _ _)).length = _
  rw [List.length_map, rowActions_length, List.length_map, columnActions_length]
  omega

theorem rowActions_nodup (selected : List Nat) (rows : Nat) (unique : selected.Nodup) :
    (rowActions selected rows).Nodup := by
  unfold rowActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩,
    List.nodup_range.map (fun _ _ eq => RowAction.original.inj eq), ?_⟩
  · apply unique.imp
    intro j k diff
    apply List.disjoint_left.mpr
    intro r hr hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hk
    rcases hr with rfl | rfl | rfl <;> simp_all
  · intro r hr s hs eq
    subst s
    obtain ⟨_, _, member⟩ := List.mem_flatMap.mp hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    simp at member

theorem columnActions_nodup (selected untouched : List Nat)
    (hs : selected.Nodup) (hu : untouched.Nodup) : (columnActions selected untouched).Nodup := by
  unfold columnActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩, hu.map (fun _ _ eq => ColumnAction.original.inj eq), ?_⟩
  · apply hs.imp
    intro j k diff
    apply List.disjoint_left.mpr
    intro c hc hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hk
    rcases hc with rfl | rfl | rfl | rfl <;> simp_all
  · intro c hc d hd eq
    subst d
    obtain ⟨_, _, member⟩ := List.mem_flatMap.mp hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
    simp at member

private theorem zero_valid : Rational.zero.valid = true := by simp [Rational.valid_iff, Rational.zero]
private theorem one_valid : Rational.one.valid = true := by simp [Rational.valid_iff, Rational.one]

theorem leftPayoff_valid (a : PayoffMatrix) (r c : Nat) (valid : a.valid r c = true)
    (i : RowAction) (j : ColumnAction) : (leftPayoff a i j).valid = true := by
  cases i <;> cases j <;> simp only [leftPayoff, encodingPart]
  all_goals try exact entry_valid a r c valid _ _
  all_goals
    repeat' (first | exact zero_valid | exact one_valid | split)

theorem rightPayoff_valid (b : PayoffMatrix) (r c : Nat) (valid : b.valid r c = true)
    (j : ColumnAction) (i : RowAction) : (rightPayoff b j i).valid = true := by
  cases j <;> cases i <;> simp only [rightPayoff]
  all_goals try exact entry_valid b r c valid _ _
  all_goals first
    | exact zero_valid
    | (split <;> first | exact zero_valid | exact one_valid)

theorem simulate_valid (rows columns : List Unit) (a b : PayoffMatrix)
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (ha : a.valid rows.length columns.length = true) (hb : b.valid columns.length rows.length = true) :
    (simulate rows columns a b).valid = true := by
  let parts := (List.range columns.length).partition (selectedColumn a)
  let rs := rowActions parts.1 rows.length
  let cs := columnActions parts.1 parts.2
  have va := table_valid rs cs (leftPayoff a) (leftPayoff_valid _ _ _ ha)
  have vb := table_valid cs rs (rightPayoff b) (rightPayoff_valid _ _ _ hb)
  obtain ⟨r, c⟩ := simulate_actionCount rows columns a b
  change (rs.map fun _ => ()).length = rows.length + 3 * parts.1.length at r
  change (cs.map fun _ => ()).length = columns.length + 3 * parts.1.length at c
  simp only [List.length_map] at r c
  have rPos : 0 < rs.length := by omega
  have cPos : 0 < cs.length := by omega
  change (tableGame rs cs (leftPayoff a) (rightPayoff b)).valid = true
  simp [tableGame, Game.valid, Edge.valid, Game.actionCount, rPos, cPos, va, vb]

theorem simulate_equilibrium (rows columns : List Unit) (a b : PayoffMatrix) (ε : Rat)
    (p : Nat → Nat → Rat) (mixed : (simulate rows columns a b).MixedProfile p)
    (supported : (simulate rows columns a b).WellSupported ε p) :
    let parts := (List.range columns.length).partition (selectedColumn a)
    let rs := rowActions parts.1 rows.length
    let cs := columnActions parts.1 parts.2
    TableEquilibrium rs cs (leftPayoff a) (rightPayoff b) ε
      (fun i => p 0 (rs.idxOf i)) (fun j => p 1 (cs.idxOf j)) := by
  dsimp only
  let parts := (List.range columns.length).partition (selectedColumn a)
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have hu : parts.2.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  exact tableGame_equilibrium _ _ _ _ (rowActions_nodup _ _ hs) (columnActions_nodup _ _ hs hu) ε p mixed supported

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
