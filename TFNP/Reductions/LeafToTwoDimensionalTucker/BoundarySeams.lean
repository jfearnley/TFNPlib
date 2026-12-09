import TFNP.Reductions.LeafToTwoDimensionalTucker.TileProfiles

/-! # Compatibility along the outer rows and columns of the tile grid -/

namespace TFNP.LeafToTwoDimensionalTucker

local notation "last" x => (tileCount (vertexCount x) - 1)

theorem topTile_bottom {x : Leaf.Instance} {column : Nat} (later : 1 < column) :
    HasProfile (tileAt x column 0).label .bottom .empty := by
  have profile := blank_profile .bottom
  simpa [tileAt, (Nat.lt_trans Nat.zero_lt_one later).ne', later.ne', GridTile.label, InteriorTile.label] using! profile

theorem bottomTile_top {x : Leaf.Instance} {column : Nat} (positive : 0 < column) :
    HasProfile (tileAt x column (last x)).label .top .empty := by
  have lastPositive := (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne'
  by_cases corner : column = last x
  · simpa [tileAt, lastPositive, positive.ne', corner, GridTile.label] using! oppositeStartCorner_top
  · have profile : HasProfile bottomStrip .top .empty := by unfold HasProfile; decide
    simpa [tileAt, lastPositive, positive.ne', corner, GridTile.label] using! profile

theorem topRow_horizontal_seam (x : Leaf.Instance) (column : Nat) (i j : Fin tileWidth)
    (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x column 0).label .right i).opposite ≠ edgeLabel (tileAt x (column+1) 0).label .left j := by
  cases column with
  | zero => exact startCorner_seam i j near
  | succ column =>
    have right : HasProfile (tileAt x (column+1) 0).label .right .empty := by
      cases column with
      | zero => exact startTurnDown_profiles .right
      | succ k => exact blank_profile .right
    have left : HasProfile (tileAt x (column+1+1) 0).label .left .empty := by
      simpa [tileAt, GridTile.label, InteriorTile.label] using! blank_profile .left
    exact seam_noComplement right left i j near.1 near.2

private theorem bottomTile_right {x : Leaf.Instance} {column : Nat} (interior : column < last x)
    (i : Fin tileWidth) : edgeLabel (tileAt x column (last x)).label .right i = bottomStrip 0 i := by
  have lastPositive := (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne'
  by_cases corner : column = 0
  · simpa [tileAt, lastPositive, corner, GridTile.label, edgeLabel] using stripCorner_right i
  · have profile : edgeLabel bottomStrip .right i = bottomStrip 0 i := rfl
    simpa [tileAt, lastPositive, corner, interior.ne, GridTile.label] using! profile

private theorem bottomTile_left {x : Leaf.Instance} {column : Nat} (positive : 0 < column)
    (i : Fin tileWidth) : edgeLabel (tileAt x column (last x)).label .left i = bottomStrip 0 i := by
  have lastPositive := (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne'
  by_cases corner : column = last x
  · simpa only [tileAt, lastPositive, positive.ne', corner, GridTile.label, edgeLabel,
      beq_iff_eq, ite_false, ite_true, bottomStrip] using oppositeStartCorner_left i
  · simp [tileAt, lastPositive, positive.ne', corner, GridTile.label, edgeLabel]

theorem bottomRow_horizontal_seam {x : Leaf.Instance} {column : Nat} (interior : column < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x column (last x)).label .right i).opposite ≠
      edgeLabel (tileAt x (column+1) (last x)).label .left j := by
  rw [bottomTile_right interior, bottomTile_left (Nat.succ_pos _)]
  let zero : Fin tileWidth := ⟨0, by decide⟩
  exact bottomStrip_noComplement zero i zero j (by decide) (by decide) near.1 near.2

private theorem leftBoundary_strips (x : Leaf.Instance) (row : Nat) : HasLeftStrip (leftBoundaryTile x row).label := by
  unfold leftBoundaryTile
  cases horizontalProfile x 0 row with
  | empty => exact leftStrip_edges
  | positiveFirst => exact leftEntry_edges
  | negativeFirst => exact leftExit_edges

private theorem leftTile_bottom {x : Leaf.Instance} {row : Nat} (interior : row < last x)
    (i : Fin tileWidth) : edgeLabel (tileAt x 0 row).label .bottom i = leftStrip i 0 := by
  cases row with
  | zero => exact startCorner_bottom i
  | succ row =>
    simpa [tileAt, interior.ne, Nat.succ_ne_zero] using (leftBoundary_strips x (row+1) i).2

private theorem leftTile_top {x : Leaf.Instance} {row : Nat} (positive : 0 < row)
    (i : Fin tileWidth) : edgeLabel (tileAt x 0 row).label .top i = leftStrip i 0 := by
  by_cases corner : row = last x
  · simpa [tileAt, corner, (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne', GridTile.label] using!
      stripCorner_top i
  · simpa [tileAt, positive.ne', corner] using (leftBoundary_strips x row i).1

theorem leftColumn_vertical_seam {x : Leaf.Instance} {row : Nat} (interior : row < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x 0 row).label .bottom i).opposite ≠ edgeLabel (tileAt x 0 (row+1)).label .top j := by
  rw [leftTile_bottom interior, leftTile_top (Nat.succ_pos _)]
  let zero : Fin tileWidth := ⟨0, by decide⟩
  exact leftStrip_noComplement i zero j zero near.1 near.2 (by decide) (by decide)

private theorem rightBoundary_vertical (x : Leaf.Instance) (column row : Nat) :
    HasProfile (rightBoundaryTile x column row).label .top .empty ∧
      HasProfile (rightBoundaryTile x column row).label .bottom .empty := by
  unfold rightBoundaryTile
  cases horizontalProfile x (column-1) row <;> constructor <;> unfold HasProfile <;> decide

private theorem rightTile_bottom {x : Leaf.Instance} {row : Nat} (interior : row < last x) :
    HasProfile (tileAt x (last x) row).label .bottom .empty := by
  have notZero := (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne'
  by_cases top : row = 0
  · simpa [tileAt, top, notZero, (lastColumn_gt_one x).ne', GridTile.label, InteriorTile.label] using! blank_profile .bottom
  · simpa [tileAt, top, interior.ne, notZero] using (rightBoundary_vertical x (last x) row).2

private theorem rightTile_top {x : Leaf.Instance} {row : Nat} (positive : 0 < row) :
    HasProfile (tileAt x (last x) row).label .top .empty := by
  have notZero := (Nat.lt_trans Nat.zero_lt_one (lastColumn_gt_one x)).ne'
  by_cases corner : row = last x
  · simpa [tileAt, corner, notZero, GridTile.label] using! oppositeStartCorner_top
  · simpa [tileAt, positive.ne', corner, notZero] using (rightBoundary_vertical x (last x) row).1

theorem rightColumn_vertical_seam {x : Leaf.Instance} {row : Nat} (interior : row < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x (last x) row).label .bottom i).opposite ≠
      edgeLabel (tileAt x (last x) (row+1)).label .top j :=
  seam_noComplement (rightTile_bottom interior) (rightTile_top (Nat.succ_pos _)) i j near.1 near.2

end TFNP.LeafToTwoDimensionalTucker
