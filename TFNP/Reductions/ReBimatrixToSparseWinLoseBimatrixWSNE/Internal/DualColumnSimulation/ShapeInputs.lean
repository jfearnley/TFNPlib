import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.ResponseBounds
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageThree

/-! # Rectangular payoff hypotheses for the two dual passes -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)

/-- The paired-twos condition must also hold for the passive matrix
between the two dual passes, when the action counts may differ. -/
def PairedTwos (rows columns : Nat) (a : PayoffMatrix) : Prop :=
  ∀ i < rows, ∀ j < columns, ∀ k < columns, j ≠ k → a.entry i j = two → a.entry i k = two →
    ∃ u < rows, ∃ v < rows, u ≠ v ∧
      (∀ t < rows, a.entry t j = Rational.one ↔ t = u) ∧
      (∀ t < rows, a.entry t k = Rational.one ↔ t = v)

structure StageTwoMatrix (rows columns : Nat) (a : PayoffMatrix) : Prop where
  row : ∀ i < rows, BimatrixStageTwo.RowShape ((List.range columns).map (a.entry i))
  column : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j)
  paired : PairedTwos rows columns a
  covered : ∀ j < columns, ∃ i < rows, 1 ≤ (a.entry i j).toRat

theorem StageTwoMatrix.ofSquare {n : Nat} {a : PayoffMatrix} (h : BimatrixStageTwo.CoveredMatrix n a) :
    StageTwoMatrix n n a := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem entry_bounds_of_columns {rows columns : Nat} {a : PayoffMatrix}
    (shape : ∀ j < columns, BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (i : Nat) (hi : i < rows) (j : Nat) (hj : j < columns) :
    0 ≤ (a.entry i j).toRat ∧ (a.entry i j).toRat ≤ 2 := by
  rcases (shape j hj).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) with h | h | h
  · simp [h]
  · norm_num [h]
  · rw [show a.entry i j = two from h, two_toRat]
    norm_num

theorem SourcePayoffs.ofStageTwo {rows columns : Nat} {a b : PayoffMatrix}
    (ha : StageTwoMatrix rows columns a) (hb : StageTwoMatrix columns rows b) : SourcePayoffs rows columns a b :=
  ⟨entry_bounds_of_columns ha.column, entry_bounds_of_columns hb.column, ha.covered, hb.covered⟩

theorem SourcePayoffs.ofStageTwoAndThree {rows columns : Nat} {a b : PayoffMatrix}
    (ha : StageTwoMatrix rows columns a) (hb : BimatrixStageThree.CoveredMatrix columns rows b) :
    SourcePayoffs rows columns a b :=
  ⟨entry_bounds_of_columns ha.column, entry_bounds_of_columns hb.2.1, ha.covered, hb.2.2⟩

theorem paired_column_one {rows columns : Nat} {a : PayoffMatrix} {p : Pair}
    (h : StageTwoMatrix rows columns a) (hp : p ∈ pairs rows columns a) (side : Bool) :
    ∃ u < rows, ∀ t < rows, a.entry t (p.column side) = Rational.one ↔ t = u := by
  obtain ⟨hi, hj, hk, diff, left, right⟩ := pairs_info hp
  obtain ⟨u, hu, v, hv, _, ul, vr⟩ := h.paired p.row hi p.left hj p.right hk diff left right
  cases side
  · exact ⟨u, hu, ul⟩
  · exact ⟨v, hv, vr⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
