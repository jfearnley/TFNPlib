import TFNP.Reductions.LeafToTwoDimensionalTucker.GridBoundary

/-! # Splitting a Tucker neighbor pair into a tile, seam, or corner -/

namespace TFNP.LeafToTwoDimensionalTucker

def AdjacentCoordinates (a b : Nat) : Prop := a ≤ b+1 ∧ b ≤ a+1

theorem adjacentCoordinates_inTile {a b : Nat} (near : AdjacentCoordinates a b)
    (same : a / tileWidth = b / tileWidth) : AdjacentCoordinates (a % tileWidth) (b % tileWidth) := by
  have first := Nat.mod_add_div a tileWidth
  have second := Nat.mod_add_div b tileWidth
  unfold AdjacentCoordinates tileWidth at *
  omega

theorem adjacentCoordinates_seam {a b : Nat} (near : AdjacentCoordinates a b)
    (ordered : a / tileWidth < b / tileWidth) :
    b / tileWidth = a / tileWidth + 1 ∧ a % tileWidth = tileWidth - 1 ∧ b % tileWidth = 0 := by
  have first := Nat.mod_add_div a tileWidth
  have second := Nat.mod_add_div b tileWidth
  have aMod := Nat.mod_lt a (by decide : 0 < tileWidth)
  have bMod := Nat.mod_lt b (by decide : 0 < tileWidth)
  unfold AdjacentCoordinates tileWidth at *
  omega

theorem sameTile_complement_isLeaf {x : Leaf.Instance} (valid : x.valid = true) {a b c d : Nat}
    (horizontal : AdjacentCoordinates a c) (vertical : AdjacentCoordinates b d)
    (sameColumn : a / tileWidth = c / tileWidth) (sameRow : b / tileWidth = d / tileWidth)
    (complement : (gridLabel x a b).opposite = gridLabel x c d) :
    Leaf.IsSolution x (.vertex (vertexBits x (rowOwner (vertexCount x) (b/tileWidth)).2.1)) := by
  let t := tileAt x (a / tileWidth) (b / tileWidth)
  have exposed : t.isExposed = true := by
    by_contra h
    have safe := t.noComplement (Bool.eq_false_iff.mpr h)
    have ⟨left, right⟩ := adjacentCoordinates_inTile horizontal sameColumn
    have ⟨top, bottom⟩ := adjacentCoordinates_inTile vertical sameRow
    let p : Fin tileWidth := ⟨a % tileWidth, Nat.mod_lt _ (by decide)⟩
    let q : Fin tileWidth := ⟨b % tileWidth, Nat.mod_lt _ (by decide)⟩
    let r : Fin tileWidth := ⟨c % tileWidth, Nat.mod_lt _ (by decide)⟩
    let s : Fin tileWidth := ⟨d % tileWidth, Nat.mod_lt _ (by decide)⟩
    apply safe p q r s left right top bottom
    simpa only [gridLabel, ← sameColumn, ← sameRow] using complement
  exact (exposedTile_isLeaf valid exposed).2

end TFNP.LeafToTwoDimensionalTucker
