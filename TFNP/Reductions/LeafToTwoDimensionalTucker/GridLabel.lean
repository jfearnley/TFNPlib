import TFNP.Reductions.LeafToTwoDimensionalTucker.LaneProfiles

/-! # Assembling the Tucker grid labels from the local route queries -/

namespace TFNP.LeafToTwoDimensionalTucker

open PTime.Encoding

inductive GridTile where
  | ordinary (tile : InteriorTile)
  | startCorner | oppositeStartCorner | stripCorner | bottomStrip | leftStrip
  | leftExit | leftEntry | rightExit | rightEntry
  | startTurnDown | startTurnRight | upperPort | lowerPort | exposedPort

def GridTile.label (tile : GridTile) (x y : Nat) : TileLabel :=
  match tile with
  | .ordinary t => t.label x y
  | .startCorner => LeafToTwoDimensionalTucker.startCorner x y
  | .oppositeStartCorner => LeafToTwoDimensionalTucker.oppositeStartCorner x y
  | .stripCorner => LeafToTwoDimensionalTucker.stripCorner x y
  | .bottomStrip => LeafToTwoDimensionalTucker.bottomStrip x y
  | .leftStrip => LeafToTwoDimensionalTucker.leftStrip x y
  | .leftExit => LeafToTwoDimensionalTucker.leftExit x y
  | .leftEntry => LeafToTwoDimensionalTucker.leftEntry x y
  | .rightExit => LeafToTwoDimensionalTucker.rightExit x y
  | .rightEntry => LeafToTwoDimensionalTucker.rightEntry x y
  | .startTurnDown => LeafToTwoDimensionalTucker.startTurnDown x y
  | .startTurnRight => LeafToTwoDimensionalTucker.startTurnRight x y
  | .upperPort => LeafToTwoDimensionalTucker.upperPort x y
  | .lowerPort => LeafToTwoDimensionalTucker.lowerPort x y
  | .exposedPort => LeafToTwoDimensionalTucker.exposedPort x y

def GridTile.isExposed : GridTile → Bool
  | .exposedPort => true
  | _ => false

theorem GridTile.noComplement (t : GridTile) (sealed : t.isExposed = false) : NoComplement t.label := by
  cases t with
  | ordinary t => exact t.noComplement
  | startCorner => exact startCorner_noComplement
  | oppositeStartCorner => exact oppositeStartCorner_noComplement
  | stripCorner => exact stripCorner_noComplement
  | bottomStrip => exact bottomStrip_noComplement
  | leftStrip => exact leftStrip_noComplement
  | leftExit => exact leftExit_noComplement
  | leftEntry => exact leftEntry_noComplement
  | rightExit => exact rightExit_noComplement
  | rightEntry => exact rightEntry_noComplement
  | startTurnDown => exact startTurnDown_noComplement
  | startTurnRight => exact startTurnRight_noComplement
  | upperPort => exact upperPort_noComplement
  | lowerPort => exact lowerPort_noComplement
  | exposedPort => contradiction

def vertexRegion (x : Leaf.Instance) (v : Nat) : Port → GridTile
  | .outbound => if v == 0 then .startTurnRight else .upperPort
  | .inbound =>
    if v == 0 then .ordinary .empty
    else if exposedInbound x (vertexBits x v) then .exposedPort else .lowerPort

def leftBoundaryTile (x : Leaf.Instance) (row : Nat) : GridTile :=
  match horizontalProfile x 0 row with
  | .empty => .leftStrip
  | .negativeFirst => .leftExit
  | .positiveFirst => .leftEntry

def rightBoundaryTile (x : Leaf.Instance) (column row : Nat) : GridTile :=
  match horizontalProfile x (column-1) row with
  | .empty => .ordinary .empty
  | .negativeFirst => .rightEntry
  | .positiveFirst => .rightExit

def tileAt (x : Leaf.Instance) (column row : Nat) : GridTile :=
  let last := tileCount (vertexCount x) - 1
  if row == 0 then
    if column == 0 then .startCorner else if column == 1 then .startTurnDown else .ordinary .empty
  else if row == last then
    if column == 0 then .stripCorner else if column == last then .oppositeStartCorner else .bottomStrip
  else if column == 0 then leftBoundaryTile x row
  else if column == last then rightBoundaryTile x column row
  else
    let (reflected, v, port) := rowOwner (vertexCount x) row
    if column == 1 && !reflected then vertexRegion x v port
    else .ordinary ((selectInterior (laneProfiles x column row)).getD .empty)

def gridLabel (x : Leaf.Instance) (column row : Nat) : TileLabel :=
  (tileAt x (column / tileWidth) (row / tileWidth)).label (column % tileWidth) (row % tileWidth)

def TileLabel.bits : TileLabel → Bits
  | .environment => [false, false]
  | .conductor => [true, true]
  | .positive => [false, true]
  | .negative => [true, false]

theorem exposedTile_isLeaf {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (openWire : (tileAt x column row).isExposed = true) :
    column = 1 ∧ Leaf.IsSolution x (.vertex (vertexBits x (rowOwner (vertexCount x) row).2.1)) := by
  simp only [tileAt] at openWire
  split at openWire
  · split at openWire
    · contradiction
    · split at openWire <;> contradiction
  · split at openWire
    · split at openWire
      · contradiction
      · split at openWire <;> contradiction
    · split at openWire
      · unfold leftBoundaryTile at openWire
        split at openWire <;> contradiction
      · split at openWire
        · unfold rightBoundaryTile at openWire
          split at openWire <;> contradiction
        · split at openWire
          · rename_i inside
            have col := beq_iff_eq.mp (Bool.and_eq_true_iff.mp inside).1
            refine ⟨col, ?_⟩
            cases p : (rowOwner (vertexCount x) row).2.2 <;> rw [p] at openWire
            · simp only [vertexRegion] at openWire
              split at openWire <;> contradiction
            · simp only [vertexRegion] at openWire
              split at openWire
              · contradiction
              · split at openWire
                · exact (exposedInbound_iff x valid _).mp (by assumption)
                · contradiction
          · contradiction

end TFNP.LeafToTwoDimensionalTucker
