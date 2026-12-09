import TFNP.Reductions.LeafToTwoDimensionalTucker.LaneMargins
import TFNP.Reductions.LeafToTwoDimensionalTucker.PortProfiles

/-! # Matching profiles of the tiles selected by the routing queries -/

namespace TFNP.LeafToTwoDimensionalTucker

local notation "last" x => (tileCount (vertexCount x) - 1)

theorem lastColumn_gt_one (x : Leaf.Instance) : 1 < last x := by
  simp [tileCount]
  have : 0 < vertexCount x := Nat.two_pow_pos _
  omega

theorem tileAt_port {x : Leaf.Instance} {v : Nat} (inside : v < vertexCount x) (p : Port) :
    tileAt x 1 (portRow v p) = vertexRegion x v p := by
  have start : 0 < portRow v p := by cases p <;> simp [portRow]
  have interior : portRow v p < last x := by
    have := portRow_lt inside p
    simp only [tileCount]
    omega
  simp [tileAt, rowOwner_portRow inside, start.ne', interior.ne, (lastColumn_gt_one x).ne]

theorem tileAt_profiles {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (positive : 0 < column) (rowPositive : 0 < row) (right : column < last x) (bottom : row < last x)
    (interior : 1 < column ∨ 2 * vertexCount x + 1 ≤ row) (side : TileSide) :
    HasProfile (tileAt x column row).label side ((laneProfiles x column row).side side) := by
  have selected := selectInterior_exists _ (laneProfiles_admissible valid positive rowPositive right interior)
  obtain ⟨tile, chosen⟩ := Option.isSome_iff_exists.mp selected
  have profile := tile.hasProfiles side
  rw [selectInterior_correct chosen] at profile
  rcases interior with columnLater | reflected
  · simp [tileAt, columnLater.ne', positive.ne', rowPositive.ne', right.ne, bottom.ne, chosen]
    exact profile
  · simp [tileAt, rowOwner_is_reflected reflected, positive.ne', rowPositive.ne', right.ne, bottom.ne, chosen]
    exact profile

private theorem leftBoundary_horizontal (x : Leaf.Instance) (row : Nat) :
    HasProfile (leftBoundaryTile x row).label .right (horizontalProfile x 0 row) := by
  unfold leftBoundaryTile
  cases horizontalProfile x 0 row with
  | empty => unfold HasProfile; decide
  | positiveFirst => exact leftEntry_wire
  | negativeFirst => exact leftExit_wire

private theorem rightBoundary_horizontal (x : Leaf.Instance) (column row : Nat) :
    HasProfile (rightBoundaryTile x column row).label .left (horizontalProfile x (column-1) row) := by
  unfold rightBoundaryTile
  cases horizontalProfile x (column-1) row with
  | empty => exact blank_profile .left
  | positiveFirst => exact rightExit_wire
  | negativeFirst => exact rightEntry_wire

private theorem vertexRegion_left (x : Leaf.Instance) (v : Nat) (p : Port) :
    HasProfile (vertexRegion x v p).label .left .empty := by
  cases p with
  | outbound => simp only [vertexRegion]; split <;> unfold HasProfile <;> decide
  | inbound =>
    simp only [vertexRegion]
    split
    · exact blank_profile .left
    · split <;> unfold HasProfile <;> decide

theorem middleTile_right {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (rowPositive : 0 < row) (right : column < last x) (bottom : row < last x) :
    HasProfile (tileAt x column row).label .right (horizontalProfile x column row) := by
  by_cases onLeft : column = 0
  · subst column
    simpa [tileAt, rowPositive.ne', bottom.ne] using leftBoundary_horizontal x row
  · by_cases inside : 1 < column ∨ 2 * vertexCount x + 1 ≤ row
    · exact tileAt_profiles valid (Nat.pos_of_ne_zero onLeft) rowPositive right bottom inside .right
    · have one : column = 1 := by omega
      subst column
      have ordinary : row < 2 * vertexCount x + 1 := by omega
      have rowEq := portRow_rowOwner rowPositive ordinary
      have vertex := rowOwner_vertex_lt (vertexCount x) row (Nat.two_pow_pos _)
      rw [← rowEq, tileAt_port vertex]
      exact vertexRegion_right_profile valid _ vertex

theorem middleTile_left {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (positive : 0 < column) (rowPositive : 0 < row) (right : column ≤ last x) (bottom : row < last x) :
    HasProfile (tileAt x column row).label .left (horizontalProfile x (column-1) row) := by
  rcases lt_or_eq_of_le right with right | rfl
  · by_cases inside : 1 < column ∨ 2 * vertexCount x + 1 ≤ row
    · simpa [WireProfiles.side, laneProfiles, positive.ne'] using
        tileAt_profiles valid positive rowPositive right bottom inside .left
    · have one : column = 1 := by omega
      subst column
      have ordinary : row < 2 * vertexCount x + 1 := by omega
      have rowEq := portRow_rowOwner rowPositive ordinary
      have vertex := rowOwner_vertex_lt (vertexCount x) row (Nat.two_pow_pos _)
      rw [Nat.sub_self, horizontalProfile_ordinary_left valid ordinary, ← rowEq, tileAt_port vertex]
      exact vertexRegion_left x _ _
  · simpa [tileAt, rowPositive.ne', bottom.ne, positive.ne'] using rightBoundary_horizontal x _ row

end TFNP.LeafToTwoDimensionalTucker
