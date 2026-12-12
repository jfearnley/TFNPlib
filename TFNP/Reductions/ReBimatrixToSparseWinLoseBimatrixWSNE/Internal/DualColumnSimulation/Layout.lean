import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Selection
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Layout
import TFNP.Data.Polymatrix.BimatrixTable

/-! # Validity and labeled actions in the dual simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)
open TypeOneColumnSimulation (entry_valid table_valid)

theorem rowActions_nodup (rows columns : Nat) (a : PayoffMatrix) :
    (rowActions (pairs rows columns a) rows).Nodup := by
  unfold rowActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩,
    List.nodup_range.map (fun _ _ equal => RowAction.original.inj equal), ?_⟩
  · apply List.pairwise_iff_forall_sublist.mpr
    intro p q pq
    have hp : p ∈ pairs rows columns a := pq.subset (by simp)
    have hq : q ∈ pairs rows columns a := pq.subset (by simp)
    have different : p ≠ q := by simpa using (pairs_nodup rows columns a).sublist pq
    have rowsDifferent : p.row ≠ q.row := fun eq => different (pairs_eq_of_row_eq hp hq eq)
    apply List.disjoint_left.mpr
    intro action ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> simp_all
  · intro x hx y hy equal
    subst y
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp at h

theorem columnActions_nodup (rows columns : Nat) (a : PayoffMatrix) :
    (columnActions (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns)).Nodup := by
  have hu : (untouchedColumns (pairs rows columns a) columns).Nodup := List.nodup_range.filter _
  unfold columnActions
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨by simp, ?_⟩,
    hu.map (fun _ _ equal => ColumnAction.original.inj equal), ?_⟩
  · apply List.pairwise_iff_forall_sublist.mpr
    intro p q pq
    have hp : p ∈ pairs rows columns a := pq.subset (by simp)
    have hq : q ∈ pairs rows columns a := pq.subset (by simp)
    have different : p ≠ q := by simpa using (pairs_nodup rows columns a).sublist pq
    have rowsDifferent : p.row ≠ q.row := fun eq => different (pairs_eq_of_row_eq hp hq eq)
    apply List.disjoint_left.mpr
    intro action ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro x hx y hy equal
    subst y
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp at h

private theorem zero_valid : Rational.zero.valid = true := by
  simp [Rational.zero, Rational.valid_iff]

private theorem one_valid : Rational.one.valid = true := by
  simp [Rational.one, Rational.valid_iff]

private theorem two_valid : two.valid = true := by
  simp [two, Rational.valid_iff]

theorem leftPayoff_valid (a : PayoffMatrix) (r c : Nat) (valid : a.valid r c = true)
    (i : RowAction) (j : ColumnAction) : (leftPayoff a i j).valid = true := by
  cases i <;> cases j <;> simp only [leftPayoff]
  all_goals first
    | exact entry_valid a r c valid _ _
    | exact zero_valid
    | (split <;> first | exact zero_valid | exact one_valid | exact two_valid)

theorem rightPayoff_valid (b : PayoffMatrix) (r c : Nat) (valid : b.valid r c = true)
    (j : ColumnAction) (i : RowAction) : (rightPayoff b j i).valid = true := by
  cases j <;> cases i <;> simp only [rightPayoff]
  all_goals first
    | exact entry_valid b r c valid _ _
    | exact zero_valid
    | (split <;> first | exact zero_valid | exact one_valid)

theorem simulate_valid (rows columns : List Unit) (a b : PayoffMatrix)
    (r : 0 < rows.length) (c : 0 < columns.length)
    (ha : a.valid rows.length columns.length = true) (hb : b.valid columns.length rows.length = true)
    (shape : ∀ j < columns.length,
      BimatrixStageTwo.ColumnShape ((List.range rows.length).map fun i => a.entry i j)) :
    (simulate rows columns a b).valid = true := by
  let selected := pairs rows.length columns.length a
  let rs := rowActions selected rows.length
  let cs := columnActions selected (untouchedColumns selected columns.length)
  have validA := table_valid rs cs (leftPayoff a) (leftPayoff_valid _ _ _ ha)
  have validB := table_valid cs rs (rightPayoff b) (rightPayoff_valid _ _ _ hb)
  obtain ⟨rowCount, colCount⟩ := simulate_actionCount rows columns a b shape
  change (rs.map fun _ => ()).length = rows.length + 4 * selected.length at rowCount
  change (cs.map fun _ => ()).length = columns.length + 3 * selected.length at colCount
  simp only [List.length_map] at rowCount colCount
  have rowPos : 0 < rs.length := by omega
  have colPos : 0 < cs.length := by omega
  change (tableGame rs cs (leftPayoff a) (rightPayoff b)).valid = true
  simp [tableGame, Game.valid, Edge.valid, Game.actionCount, rowPos, colPos, validA, validB]

theorem simulate_equilibrium (rows columns : List Unit) (a b : PayoffMatrix)
    (ε : Rat) (p : Nat → Nat → Rat) (mixed : (simulate rows columns a b).MixedProfile p)
    (supported : (simulate rows columns a b).WellSupported ε p) :
    let selected := pairs rows.length columns.length a
    let rs := rowActions selected rows.length
    let cs := columnActions selected (untouchedColumns selected columns.length)
    TableEquilibrium rs cs (leftPayoff a) (rightPayoff b) ε
      (fun i => p 0 (rs.idxOf i)) (fun j => p 1 (cs.idxOf j)) := by
  dsimp only
  exact tableGame_equilibrium _ _ _ _ (rowActions_nodup _ _ _) (columnActions_nodup _ _ _) ε p mixed supported

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
