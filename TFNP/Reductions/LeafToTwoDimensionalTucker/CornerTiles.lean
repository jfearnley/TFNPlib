import TFNP.Reductions.LeafToTwoDimensionalTucker.BoundaryTiles

/-! # Corner tiles and the distinguished Leaf wire

The distinguished wire starts in the upper left and leaves to the right.
At the opposite corner its boundary labels are complemented and reversed.
The other corner pair joins the two boundary strips and provides the blank
antipodal corner.
-/

namespace TFNP.LeafToTwoDimensionalTucker

def bottomStrip : Tile := fun _ y =>
  match y with
  | 12 => .conductor
  | 11 => .positive
  | _ => .environment

def startCorner : Tile := fun x y =>
  match y with
  | 5 => .negative
  | 6 => .conductor
  | 7 => if x == 0 then .conductor else .positive
  | _ => if 7 < y then leftStrip x y else .environment

def oppositeStartCorner : Tile := fun x y =>
  if y == 12 || (x == 12 && 7 < y) then .conductor
  else if y == 11 || (x == 11 && 7 ≤ y) || (x == 12 && y == 7) then .positive
  else .environment

def stripCorner : Tile := fun x y =>
  if x == 0 || y == 12 then .conductor
  else if x == 1 || y == 11 then .positive else .environment

theorem bottomStrip_noComplement : NoComplement bottomStrip := noComplement_of_check (by decide)
theorem startCorner_noComplement : NoComplement startCorner := noComplement_of_check (by decide)
theorem oppositeStartCorner_noComplement : NoComplement oppositeStartCorner := noComplement_of_check (by decide)
theorem stripCorner_noComplement : NoComplement stripCorner := noComplement_of_check (by decide)

def AntipodalRows (top bottom : Tile) : Prop :=
  ∀ i : Fin tileWidth, edgeLabel top .top i = (edgeLabel bottom .bottom (flipOffset i)).opposite

theorem startCorner_antipodal_sides : AntipodalSides startCorner oppositeStartCorner := by
  unfold AntipodalSides
  decide

theorem startCorner_antipodal_rows : AntipodalRows startCorner oppositeStartCorner := by
  unfold AntipodalRows
  decide

theorem stripCorner_antipodal_sides : AntipodalSides stripCorner blank := by unfold AntipodalSides; decide
theorem stripCorner_antipodal_rows : AntipodalRows blank stripCorner := by unfold AntipodalRows; decide
theorem bottomStrip_antipodal_rows : AntipodalRows blank bottomStrip := by unfold AntipodalRows; decide

theorem startCorner_wire : HasProfile startCorner .right .negativeFirst := by unfold HasProfile; decide
theorem oppositeStartCorner_top : HasProfile oppositeStartCorner .top .empty := by unfold HasProfile; decide

theorem startCorner_bottom : ∀ i : Fin tileWidth, edgeLabel startCorner .bottom i = leftStrip i 0 := by decide
theorem stripCorner_top : ∀ i : Fin tileWidth, edgeLabel stripCorner .top i = leftStrip i 0 := by decide

theorem stripCorner_right : ∀ i : Fin tileWidth,
    edgeLabel stripCorner .right i = edgeLabel bottomStrip .left i := by decide

theorem oppositeStartCorner_left : ∀ i : Fin tileWidth,
    edgeLabel oppositeStartCorner .left i = edgeLabel bottomStrip .right i := by decide

end TFNP.LeafToTwoDimensionalTucker
