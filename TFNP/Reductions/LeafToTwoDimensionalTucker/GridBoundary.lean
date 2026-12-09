import TFNP.Reductions.LeafToTwoDimensionalTucker.GridLabel

/-! # Antipodal boundary labels of the assembled Tucker grid -/

namespace TFNP.LeafToTwoDimensionalTucker

open LocalOpt (unsigned)

private theorem isolatedRoutes_boundary {n v : Nat} (inside : v < n) (y : Nat) :
    let routes := isolatedRoutes v
    let last := tileCount n-1
    crosses routes (crossesEast (last-1) y) = false ∧ crosses routes (crossesWest (last-1) y) = false ∧
    crosses routes (crossesEast 0 (last-y)) = false ∧ crosses routes (crossesWest 0 (last-y)) = false := by
  have size := portRow_lt inside .outbound
  have column : portColumn v .outbound ≤ tileCount n-1-1 := by unfold portColumn tileCount; omega
  have first : 1 ≤ tileCount n-1-1 := by unfold tileCount; omega
  have positive : 0 < portColumn v .outbound := by simp [portColumn]
  simp [isolatedRoutes, crosses, crossesEast, crossesWest, reverseSegment, List.zip, vertexTile,
    column, first, positive.ne.symm]
  grind

private theorem portRoutes_boundary {x : Leaf.Instance} (valid : x.valid = true) {v row : Nat} (p : Port)
    (vertex : v < vertexCount x) (onGrid : row < tileCount (vertexCount x)) :
    let routes := portRoutes x v p
    let last := tileCount (vertexCount x)-1
    (crosses routes (crossesEast (last-1) row) = crosses routes (crossesWest 0 (last-row))) ∧
    (crosses routes (crossesWest (last-1) row) = crosses routes (crossesEast 0 (last-row))) ∧
    (crosses routes (crossesEast (last-1) row) && crosses routes (crossesWest (last-1) row)) = false := by
  cases first : portNeighbor x (vertexBits x v) .outbound with
  | none =>
    obtain ⟨east, west, east', west'⟩ := isolatedRoutes_boundary vertex row
    simp [portRoutes, first, east, west, east', west']
  | some neighbor =>
    cases edge : portNeighbor x (vertexBits x v) p with
    | none => simp [portRoutes, routesAtPort, first, edge, crosses]
    | some w =>
      obtain ⟨wInside, different⟩ := neighbor_position valid vertex edge
      rcases different.lt_or_gt with forward | backward
      · simpa [portRoutes, first, routesAtPort, edge, unsigned_vertexBits vertex, forward, vertexCount] using
          edgeRoutes_boundary forward wInside p (portFor x w (vertexBits x v)) row onGrid
      · simpa [portRoutes, first, routesAtPort, edge, unsigned_vertexBits vertex, Nat.not_lt_of_gt backward,
          vertexCount] using edgeRoutes_boundary backward vertex (portFor x w (vertexBits x v)) p row onGrid

theorem boundaryProfiles_antipodal {x : Leaf.Instance} (valid : x.valid = true) {row : Nat}
    (inside : row < tileCount (vertexCount x)) :
    horizontalProfile x 0 (tileCount (vertexCount x)-1-row) =
      (horizontalProfile x (tileCount (vertexCount x)-1-1) row).reverse := by
  let last := tileCount (vertexCount x)-1
  let routes := rowRoutes x row
  have bound := rowOwner_vertex_lt (vertexCount x) row (Nat.two_pow_pos _)
  have info :
      (crosses routes (crossesEast (last-1) row) = crosses routes (crossesWest 0 (last-row))) ∧
      (crosses routes (crossesWest (last-1) row) = crosses routes (crossesEast 0 (last-row))) ∧
      (crosses routes (crossesEast (last-1) row) && crosses routes (crossesWest (last-1) row)) = false :=
    portRoutes_boundary valid (rowOwner (vertexCount x) row).2.2 bound inside
  simp only [horizontalProfile, rowRoutes_antipodal x row inside]
  rw [← info.1, ← info.2.1]
  cases east : crosses routes (crossesEast (last-1) row) <;>
    cases west : crosses routes (crossesWest (last-1) row) <;>
      simp_all [Profile.reverse]

private theorem lastTile_gt_one (x : Leaf.Instance) : 1 < tileCount (vertexCount x)-1 := by
  have positive : 0 < vertexCount x := Nat.two_pow_pos _
  unfold tileCount
  omega

theorem verticalTiles_antipodal {x : Leaf.Instance} (valid : x.valid = true) {row : Nat}
    (fits : row < tileCount (vertexCount x)) :
    let last := tileCount (vertexCount x)-1
    AntipodalSides (tileAt x 0 row).label (tileAt x last (last-row)).label := by
  let last := tileCount (vertexCount x)-1
  have nonzero : last ≠ 0 := by have := lastTile_gt_one x; omega
  change AntipodalSides (tileAt x 0 row).label (tileAt x last (last-row)).label
  rcases lt_trichotomy row last with before | rfl | after
  · by_cases zero : row = 0
    · subst row
      simp only [tileAt, ← show last = tileCount (vertexCount x)-1 from rfl, Nat.sub_zero,
        beq_iff_eq, nonzero, ↓reduceIte]
      exact startCorner_antipodal_sides
    · have reflected : last-row ≠ 0 := by omega
      have other : last-row ≠ last := by omega
      have profiles := boundaryProfiles_antipodal valid (row := last-row) (by unfold last at *; omega)
      have back : last-(last-row) = row := by omega
      change horizontalProfile x 0 (last-(last-row)) = (horizontalProfile x (last-1) (last-row)).reverse at profiles
      rw [back] at profiles
      simp only [tileAt, ← show last = tileCount (vertexCount x)-1 from rfl, beq_iff_eq, zero, reflected, before.ne,
        other, nonzero, ↓reduceIte]
      simp only [leftBoundaryTile, rightBoundaryTile, profiles]
      cases horizontalProfile x (last-1) (last-row) with
      | empty => exact leftStrip_antipodal_blank
      | positiveFirst => exact leftExit_antipodal_rightExit
      | negativeFirst => exact leftEntry_antipodal_rightEntry
  · simp only [Nat.sub_self, tileAt, ← show last = tileCount (vertexCount x)-1 from rfl,
      beq_iff_eq, nonzero, ↓reduceIte]
    have notOne : last ≠ 1 := Nat.ne_of_gt (lastTile_gt_one x)
    simp only [notOne, ↓reduceIte]
    exact stripCorner_antipodal_sides
  · exact (by unfold last at after; omega : False).elim

theorem horizontalTiles_antipodal (x : Leaf.Instance) {column : Nat}
    (fits : column < tileCount (vertexCount x)) :
    let last := tileCount (vertexCount x)-1
    AntipodalRows (tileAt x column 0).label (tileAt x (last-column) last).label := by
  let last := tileCount (vertexCount x)-1
  have positive : 1 < last := lastTile_gt_one x
  have nonzero : last ≠ 0 := by omega
  change AntipodalRows (tileAt x column 0).label (tileAt x (last-column) last).label
  by_cases zero : column = 0
  · subst column
    simp only [tileAt, ← show last = tileCount (vertexCount x)-1 from rfl, Nat.sub_zero,
      beq_iff_eq, nonzero, ↓reduceIte]
    exact startCorner_antipodal_rows
  · by_cases edge : column = last
    · subst column
      have notOne : last ≠ 1 := by omega
      simp only [tileAt, ← show last = tileCount (vertexCount x)-1 from rfl, Nat.sub_self,
        beq_iff_eq, nonzero, notOne, ↓reduceIte]
      exact stripCorner_antipodal_rows
    · have across : last-column ≠ 0 := by unfold last at *; omega
      have point : last-column ≠ last := by unfold last at *; omega
      simp only [tileAt, ← show last = tileCount (vertexCount x)-1 from rfl, beq_iff_eq,
        zero, nonzero, across, point, ↓reduceIte]
      split
      · intro i
        change edgeLabel startTurnDown .top i = (edgeLabel bottomStrip .bottom (flipOffset i)).opposite
        rw [show edgeLabel startTurnDown .top i = .environment from startTurnDown_profiles .top i]
        exact bottomStrip_antipodal_rows i
      · exact bottomStrip_antipodal_rows

def gridBound (x : Leaf.Instance) : Nat := tileWidth * tileCount (vertexCount x) - 1

private theorem tileIndex_lt {count point : Nat} (fits : point ≤ tileWidth * count - 1)
    (positive : 0 < count) : point / tileWidth < count := by
  unfold tileWidth at *
  omega

private theorem splitAntipode {count point : Nat} (fits : point ≤ tileWidth * count - 1) (positive : 0 < count) :
    let flip := tileWidth * count - 1 - point
    flip / tileWidth = count - 1 - point / tileWidth ∧ flip % tileWidth = tileWidth - 1 - point % tileWidth := by
  have index := tileIndex_lt fits positive
  have rem := Nat.mod_lt point (by decide : 0 < tileWidth)
  have decomp := Nat.mod_add_div point tileWidth
  have address : tileWidth * count - 1 - point =
      (tileWidth - 1 - point % tileWidth) + tileWidth * (count - 1 - point / tileWidth) := by
    unfold tileWidth at *
    omega
  have small : tileWidth - 1 - point % tileWidth < tileWidth := by unfold tileWidth at *; omega
  dsimp only
  rw [address, Nat.add_mul_div_left _ _ (by decide : 0 < tileWidth),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem tileCount_pos (x : Leaf.Instance) : 0 < tileCount (vertexCount x) := by simp [tileCount]

theorem gridLabel_left_antipodal {x : Leaf.Instance} (valid : x.valid = true) {y : Nat} (inside : y ≤ gridBound x) :
    gridLabel x 0 y = (gridLabel x (gridBound x) (gridBound x-y)).opposite := by
  have count := tileCount_pos x
  have zero : 0 ≤ gridBound x := Nat.zero_le _
  obtain ⟨colIndex, colOffset⟩ := splitAntipode zero count
  simp only [Nat.sub_zero, Nat.zero_div, Nat.zero_mod] at colIndex colOffset
  obtain ⟨rowIndex, rowOffset⟩ := splitAntipode inside count
  let i : Fin tileWidth := ⟨y % tileWidth, Nat.mod_lt _ (by decide)⟩
  have atEdge := verticalTiles_antipodal valid (tileIndex_lt inside count) i
  simpa only [gridLabel, Nat.zero_div, Nat.zero_mod, colIndex, colOffset, rowIndex, rowOffset,
    edgeLabel, flipOffset, i, gridBound] using atEdge

theorem gridLabel_top_antipodal (x : Leaf.Instance) {column : Nat} (inside : column ≤ gridBound x) :
    gridLabel x column 0 = (gridLabel x (gridBound x-column) (gridBound x)).opposite := by
  have count := tileCount_pos x
  have zero : 0 ≤ gridBound x := Nat.zero_le _
  obtain ⟨rowIndex, rowOffset⟩ := splitAntipode zero count
  simp only [Nat.sub_zero, Nat.zero_div, Nat.zero_mod] at rowIndex rowOffset
  obtain ⟨colIndex, colOffset⟩ := splitAntipode inside count
  let i : Fin tileWidth := ⟨column % tileWidth, Nat.mod_lt _ (by decide)⟩
  have atEdge := horizontalTiles_antipodal x (tileIndex_lt inside count) i
  simpa only [gridLabel, Nat.zero_div, Nat.zero_mod, colIndex, colOffset, rowIndex, rowOffset,
    edgeLabel, flipOffset, i, gridBound] using atEdge

@[simp] private theorem TileLabel.opposite_twice (label : TileLabel) : label.opposite.opposite = label := by
  cases label <;> rfl

theorem gridLabel_antipodal {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (width : column ≤ gridBound x) (height : row ≤ gridBound x)
    (boundary : column = 0 ∨ row = 0 ∨ column = gridBound x ∨ row = gridBound x) :
    gridLabel x column row = (gridLabel x (gridBound x-column) (gridBound x-row)).opposite := by
  rcases boundary with rfl | rfl | rfl | rfl
  · simpa only [Nat.sub_zero] using gridLabel_left_antipodal valid height
  · simpa only [Nat.sub_zero] using gridLabel_top_antipodal x width
  · have opposite := gridLabel_left_antipodal valid (y := gridBound x-row) (by omega)
    rw [show gridBound x - (gridBound x-row) = row by omega] at opposite
    simpa only [Nat.sub_self, TileLabel.opposite_twice] using (congrArg TileLabel.opposite opposite).symm
  · have opposite := gridLabel_top_antipodal x (column := gridBound x-column) (by omega)
    rw [show gridBound x - (gridBound x-column) = column by omega] at opposite
    simpa only [Nat.sub_self, TileLabel.opposite_twice] using (congrArg TileLabel.opposite opposite).symm

end TFNP.LeafToTwoDimensionalTucker
