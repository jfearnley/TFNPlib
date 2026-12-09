import TFNP.Reductions.LeafToTwoDimensionalTucker.CornerTiles

/-! # The two ports of a vertex and the exposed inbound wire -/

namespace TFNP.LeafToTwoDimensionalTucker

def upperPort : Tile := fun x y => (elbow x y).reverseWire

def lowerPort : Tile := fun x y => upperPort (tileWidth-1-y) x

/-- The absent inbound edge leaves the conductor exposed inside the tile.
The cut is separated from every side that meets the adjoining wire. -/
def exposedPort : Tile := fun x y => if x < 9 then lowerPort x y else .environment

def startTurnDown : Tile := quarterTurn upperPort

def startTurnRight : Tile := fun x y => (upperPort x (tileWidth-1-y)).reverseWire

theorem upperPort_noComplement : NoComplement upperPort := reverseWire_noComplement elbow_noComplement
theorem lowerPort_noComplement : NoComplement lowerPort := noComplement_of_check (by decide)
theorem startTurnDown_noComplement : NoComplement startTurnDown := quarterTurn_noComplement upperPort_noComplement
theorem startTurnRight_noComplement : NoComplement startTurnRight := noComplement_of_check (by decide)

theorem startTurnDown_profiles (s : TileSide) : HasProfile startTurnDown s
    (match s with | .left => .negativeFirst | .bottom => .positiveFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem startTurnRight_profiles (s : TileSide) : HasProfile startTurnRight s
    (match s with | .top => .positiveFirst | .right => .negativeFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem upperPort_profiles (s : TileSide) : HasProfile upperPort s
    (match s with | .bottom | .right => .negativeFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem lowerPort_profiles (s : TileSide) : HasProfile lowerPort s
    (match s with | .top => .negativeFirst | .right => .positiveFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem exposedPort_profiles (s : TileSide) : HasProfile exposedPort s
    (match s with | .top => .negativeFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem exposedPort_complement : (exposedPort 8 6).opposite = exposedPort 9 6 := by decide

theorem exposedPort_localizes (x y a b : Fin tileWidth)
    (left : (x : Nat) ≤ (a : Nat)+1) (right : (a : Nat) ≤ (x : Nat)+1)
    (top : (y : Nat) ≤ (b : Nat)+1) (bottom : (b : Nat) ≤ (y : Nat)+1)
    (complement : (exposedPort x y).opposite = exposedPort a b) :
    ((x : Nat) = 8 ∧ (a : Nat) = 9) ∨ ((x : Nat) = 9 ∧ (a : Nat) = 8) := by
  by_cases xIn : (x : Nat) < 9 <;> by_cases aIn : (a : Nat) < 9
  · have original := lowerPort_noComplement x y a b left right top bottom
    exact (original (by simpa only [exposedPort, xIn, aIn, ↓reduceIte] using complement)).elim
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · simp [exposedPort, xIn, aIn, TileLabel.opposite] at complement

end TFNP.LeafToTwoDimensionalTucker
