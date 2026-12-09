import TFNP.Reductions.LeafToTwoDimensionalTucker.ColumnSeams
import TFNP.Reductions.LeafToTwoDimensionalTucker.GridCorners

/-! # Recovering a leaf from a complementary pair on the assembled grid -/

namespace TFNP.LeafToTwoDimensionalTucker

local notation "last" x => (tileCount (vertexCount x) - 1)

theorem tiles_horizontal_seam {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (inGrid : row ≤ last x) (interior : column < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x column row).label .right i).opposite ≠
      edgeLabel (tileAt x (column+1) row).label .left j := by
  by_cases top : row = 0
  · subst row
    exact topRow_horizontal_seam x column i j near
  · rcases lt_or_eq_of_le inGrid with middle | rfl
    · have above := middleTile_right valid (Nat.pos_of_ne_zero top) interior middle
      have below := middleTile_left valid (Nat.succ_pos column) (Nat.pos_of_ne_zero top) (by omega) middle
      rw [Nat.succ_sub_one] at below
      exact seam_noComplement above below i j near.1 near.2
    · exact bottomRow_horizontal_seam interior i j near

private theorem tileIndex_le (x : Leaf.Instance) {i : Nat} (fits : i ≤ gridBound x) :
    i / tileWidth ≤ last x := by
  unfold gridBound tileWidth at *
  omega

private def offset (i : Nat) : Fin tileWidth := ⟨i % tileWidth, Nat.mod_lt _ (by decide)⟩

private theorem acrossColumns_noComplement {x : Leaf.Instance} (valid : x.valid = true)
    {a b c d : Nat} (horizontal : AdjacentCoordinates a c) (vertical : AdjacentCoordinates b d)
    (fitsB : b ≤ gridBound x) (fitsC : c ≤ gridBound x)
    (across : a / tileWidth < c / tileWidth) (same : b / tileWidth = d / tileWidth) :
    (gridLabel x a b).opposite ≠ gridLabel x c d := by
  obtain ⟨next, finish, start⟩ := adjacentCoordinates_seam horizontal across
  have inGrid := tileIndex_le x fitsB
  have inside : a / tileWidth < last x := across.trans_le (tileIndex_le x fitsC)
  have near : AdjacentCoordinates (offset b) (offset d) := adjacentCoordinates_inTile vertical same
  simpa only [edgeLabel, offset, Fin.val_mk, gridLabel, next, finish, start, ← same] using
    tiles_horizontal_seam valid inGrid inside (offset b) (offset d) near

private theorem acrossRows_noComplement {x : Leaf.Instance} (valid : x.valid = true)
    {a b c d : Nat} (horizontal : AdjacentCoordinates a c) (vertical : AdjacentCoordinates b d)
    (fitsA : a ≤ gridBound x) (fitsD : d ≤ gridBound x)
    (same : a / tileWidth = c / tileWidth) (between : b / tileWidth < d / tileWidth) :
    (gridLabel x a b).opposite ≠ gridLabel x c d := by
  obtain ⟨next, finish, start⟩ := adjacentCoordinates_seam vertical between
  have inGrid := tileIndex_le x fitsA
  have inside : b / tileWidth < last x := between.trans_le (tileIndex_le x fitsD)
  have near : AdjacentCoordinates (offset a) (offset c) := adjacentCoordinates_inTile horizontal same
  simpa only [edgeLabel, offset, Fin.val_mk, gridLabel, next, finish, start, ← same] using
    tiles_vertical_seam valid inGrid inside (offset a) (offset c) near

private theorem opposite_symm {p q : TileLabel} (opposite : p.opposite = q) : q.opposite = p := by
  rw [← opposite]
  cases p <;> rfl

theorem gridLabel_complement_isLeaf {x : Leaf.Instance} (valid : x.valid = true) {a b c d : Nat}
    (horizontal : AdjacentCoordinates a c) (vertical : AdjacentCoordinates b d)
    (fitsA : a ≤ gridBound x) (fitsB : b ≤ gridBound x) (fitsC : c ≤ gridBound x) (fitsD : d ≤ gridBound x)
    (complement : (gridLabel x a b).opposite = gridLabel x c d) :
    Leaf.IsSolution x (.vertex (vertexBits x (rowOwner (vertexCount x) (b / tileWidth)).2.1)) := by
  by_cases sameColumn : a / tileWidth = c / tileWidth
  · by_cases sameRow : b / tileWidth = d / tileWidth
    · exact sameTile_complement_isLeaf valid horizontal vertical sameColumn sameRow complement
    · rcases Ne.lt_or_gt sameRow with forward | backward
      · exact (acrossRows_noComplement valid horizontal vertical fitsA fitsD sameColumn forward complement).elim
      · exact (acrossRows_noComplement valid horizontal.symm vertical.symm fitsC fitsB sameColumn.symm backward
          (opposite_symm complement)).elim
  · by_cases sameRow : b / tileWidth = d / tileWidth
    · rcases Ne.lt_or_gt sameColumn with forward | backward
      · exact (acrossColumns_noComplement valid horizontal vertical fitsB fitsC forward sameRow complement).elim
      · exact (acrossColumns_noComplement valid horizontal.symm vertical.symm fitsD fitsA backward sameRow.symm
          (opposite_symm complement)).elim
    · exact (diagonalTiles_noComplement horizontal vertical fitsA fitsB fitsC fitsD sameColumn sameRow complement).elim

end TFNP.LeafToTwoDimensionalTucker
