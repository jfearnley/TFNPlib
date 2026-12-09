import TFNP.Reductions.LeafToTwoDimensionalTucker.InteriorTiles

/-!
# Antipodal crossings of the vertical sides

The left tile bends the boundary conductor around the wire. Its outer
profile is the complement of the reversed profile of the right tile. The
left tile's two horizontal sides retain the ordinary boundary strip.
See Aisenberg, Bonet and Buss, Figures 5–8 of
[2-D Tucker is PPA complete](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TuckerPPA/paper.pdf).
-/

namespace TFNP.LeafToTwoDimensionalTucker

def leftStrip : Tile := fun x _ =>
  match x with
  | 0 => .conductor
  | 1 => .positive
  | _ => .environment

def leftExit : Tile := fun x y =>
  match y with
  | 5 => if x < 2 then .positive else if 3 ≤ x then .negative else .environment
  | 6 => if 6 ≤ x then .conductor else if x == 5 then .negative else .environment
  | 7 => if x < 6 then .negative else if x == 6 then .conductor else .positive
  | 8 => if x < 7 then .conductor else if x == 7 then .positive else .environment
  | 9 => if x == 0 then .conductor else if x ≤ 7 then .positive else .environment
  | _ => leftStrip x y

def leftEntry : Tile := fun x y => leftExit x (tileWidth-1-y)

def rightExit : Tile := straight

def rightEntry : Tile := fun x y => (straight x y).reverseWire

theorem leftStrip_noComplement : NoComplement leftStrip := noComplement_of_check (by decide)
theorem leftExit_noComplement : NoComplement leftExit := noComplement_of_check (by decide)
theorem leftEntry_noComplement : NoComplement leftEntry := noComplement_of_check (by decide)
theorem rightExit_noComplement : NoComplement rightExit := straight_noComplement
theorem rightEntry_noComplement : NoComplement rightEntry := reverseWire_noComplement straight_noComplement

def flipOffset (i : Fin tileWidth) : Fin tileWidth :=
  ⟨tileWidth-1-i, by have := i.isLt; omega⟩

def AntipodalSides (left right : Tile) : Prop :=
  ∀ i : Fin tileWidth, edgeLabel left .left i = (edgeLabel right .right (flipOffset i)).opposite

theorem leftStrip_antipodal_blank : AntipodalSides leftStrip blank := by unfold AntipodalSides; decide
theorem leftExit_antipodal_rightExit : AntipodalSides leftExit rightExit := by unfold AntipodalSides; decide
theorem leftEntry_antipodal_rightEntry : AntipodalSides leftEntry rightEntry := by unfold AntipodalSides; decide

theorem leftExit_wire : HasProfile leftExit .right .negativeFirst := by unfold HasProfile; decide
theorem leftEntry_wire : HasProfile leftEntry .right .positiveFirst := by unfold HasProfile; decide
theorem rightExit_wire : HasProfile rightExit .left .positiveFirst := straight_profile .left
theorem rightEntry_wire : HasProfile rightEntry .left .negativeFirst := by unfold HasProfile; decide

def HasLeftStrip (tile : Tile) : Prop :=
  ∀ i : Fin tileWidth, edgeLabel tile .top i = leftStrip i 0 ∧ edgeLabel tile .bottom i = leftStrip i 0

theorem leftStrip_edges : HasLeftStrip leftStrip := by unfold HasLeftStrip; decide
theorem leftExit_edges : HasLeftStrip leftExit := by unfold HasLeftStrip; decide
theorem leftEntry_edges : HasLeftStrip leftEntry := by unfold HasLeftStrip; decide

theorem noComplement_left_seam {upper lower : Tile} (above : HasLeftStrip upper) (below : HasLeftStrip lower)
    (i j : Fin tileWidth) (forward : (i : Nat) ≤ (j : Nat)+1) (backward : (j : Nat) ≤ (i : Nat)+1) :
    (edgeLabel upper .bottom i).opposite ≠ edgeLabel lower .top j := by
  rw [(above i).2, (below j).1]
  let zero : Fin tileWidth := ⟨0, by decide⟩
  exact leftStrip_noComplement i zero j zero forward backward (by simp [zero]) (by simp [zero])

end TFNP.LeafToTwoDimensionalTucker
