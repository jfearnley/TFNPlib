import TFNP.Reductions.LeafToTwoDimensionalTucker.GridAdjacency

/-! # A pair of neighboring points in diagonally adjacent tiles -/

namespace TFNP.LeafToTwoDimensionalTucker

def CornerOffset (i : Nat) : Prop := i = 0 ∨ i = tileWidth-1

theorem InteriorTile.corner (tile : InteriorTile) {i j : Nat} (x : CornerOffset i) (y : CornerOffset j) :
    tile.label i j = .environment := by
  induction tile generalizing i j with
  | empty => rfl
  | straight => rcases y with rfl | rfl <;> rfl
  | elbow => rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> rfl
  | crossing => rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> rfl
  | quarterTurn t ih =>
    have flipped : CornerOffset (tileWidth-1-i) := by
      rcases x with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (Nat.sub_self _)
    exact ih y flipped
  | reverseWire t ih =>
    change (t.label i j).reverseWire = .environment
    rw [ih x y]
    rfl

def CornerCanCross (offset index last : Nat) : Prop :=
  (offset = 0 ∧ 0 < index) ∨ (offset = tileWidth-1 ∧ index < last)

private theorem CornerCanCross.corner {offset index last : Nat} (can : CornerCanCross offset index last) :
    CornerOffset offset := can.imp And.left And.left

private theorem CornerCanCross.first {offset last : Nat} (can : CornerCanCross offset 0 last) :
    offset = tileWidth-1 := can.resolve_left (by simp) |>.1

private theorem CornerCanCross.last {offset last : Nat} (can : CornerCanCross offset last last) :
    offset = 0 := can.resolve_right (by simp) |>.1

private theorem leftBoundary_corner (x : Leaf.Instance) (row y : Nat) (corner : CornerOffset y) :
    (leftBoundaryTile x row).label (tileWidth-1) y = .environment := by
  rcases corner with rfl | rfl <;> unfold leftBoundaryTile <;> split <;> rfl

private theorem rightBoundary_corner (x : Leaf.Instance) (column row y : Nat) (corner : CornerOffset y) :
    (rightBoundaryTile x column row).label 0 y = .environment := by
  rcases corner with rfl | rfl <;> unfold rightBoundaryTile <;> split <;> rfl

private theorem vertexRegion_corner (x : Leaf.Instance) (v : Nat) (p : Port) {i j : Nat}
    (first : CornerOffset i) (second : CornerOffset j) : (vertexRegion x v p).label i j = .environment := by
  rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> cases p <;>
    simp only [vertexRegion] <;> split <;> first | rfl | split <;> rfl

theorem tileAt_clearCorner (x : Leaf.Instance) {column row i j : Nat}
    (horizontal : CornerCanCross i column (tileCount (vertexCount x)-1))
    (vertical : CornerCanCross j row (tileCount (vertexCount x)-1)) :
    (tileAt x column row).label i j = .environment := by
  simp only [tileAt, beq_iff_eq]
  split
  · rename_i rowZero
    subst row
    rw [vertical.first]
    split
    · rename_i colZero
      subst column
      rw [horizontal.first]
      rfl
    · split <;> rcases horizontal.corner with rfl | rfl <;> rfl
  · split
    · rename_i rowLast
      subst row
      rw [vertical.last]
      split
      · rename_i colZero
        subst column
        rw [horizontal.first]
        rfl
      · split
        · rename_i colLast
          subst column
          rw [horizontal.last]
          rfl
        · rfl
    · split
      · rename_i colZero
        subst column
        rw [horizontal.first]
        exact leftBoundary_corner x row j vertical.corner
      · split
        · rename_i colLast
          subst column
          rw [horizontal.last]
          exact rightBoundary_corner x _ row j vertical.corner
        · split
          · exact vertexRegion_corner x _ _ horizontal.corner vertical.corner
          · exact InteriorTile.corner _ horizontal.corner vertical.corner

theorem diagonalTiles_noComplement {x : Leaf.Instance} {a b c d : Nat}
    (horizontal : AdjacentCoordinates a c) (vertical : AdjacentCoordinates b d)
    (fitsA : a ≤ gridBound x) (fitsB : b ≤ gridBound x) (fitsC : c ≤ gridBound x) (fitsD : d ≤ gridBound x)
    (across : a / tileWidth ≠ c / tileWidth) (between : b / tileWidth ≠ d / tileWidth) :
    (gridLabel x a b).opposite ≠ gridLabel x c d := by
  have size : 0 < tileCount (vertexCount x) := by simp [tileCount]
  have tileFits (v : Nat) (fits : v ≤ gridBound x) : v / tileWidth < tileCount (vertexCount x) := by
    unfold gridBound tileWidth at *
    omega
  have crossBoth {p q : Nat} (fitP : p ≤ gridBound x) (fitQ : q ≤ gridBound x)
      (near : AdjacentCoordinates p q) (diff : p / tileWidth ≠ q / tileWidth) :
      CornerCanCross (p % tileWidth) (p / tileWidth) (tileCount (vertexCount x)-1) ∧
        CornerCanCross (q % tileWidth) (q / tileWidth) (tileCount (vertexCount x)-1) := by
    rcases diff.lt_or_gt with forward | backward
    · obtain ⟨next, endP, startQ⟩ := adjacentCoordinates_seam near forward
      have qFits := tileFits q fitQ
      exact ⟨Or.inr ⟨endP, by omega⟩, Or.inl ⟨startQ, next.symm ▸ Nat.succ_pos _⟩⟩
    · obtain ⟨next, endQ, startP⟩ := adjacentCoordinates_seam near.symm backward
      have pFits := tileFits p fitP
      exact ⟨Or.inl ⟨startP, next.symm ▸ Nat.succ_pos _⟩, Or.inr ⟨endQ, by omega⟩⟩
  obtain ⟨aCorner, cCorner⟩ := crossBoth fitsA fitsC horizontal across
  obtain ⟨bCorner, dCorner⟩ := crossBoth fitsB fitsD vertical between
  simp [gridLabel, tileAt_clearCorner x aCorner bCorner, tileAt_clearCorner x cCorner dCorner, TileLabel.opposite]

end TFNP.LeafToTwoDimensionalTucker
