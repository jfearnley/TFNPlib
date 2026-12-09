import TFNP.Data.GridCoordinates
import TFNP.Reductions.LeafToTwoDimensionalTucker.RouteQueries
import TFNP.Reductions.LeafToTwoDimensionalTucker.TileSelection

/-! # Reading the wire profiles along the seams of the tiled grid -/

namespace TFNP.LeafToTwoDimensionalTucker

open PTime.Encoding
open LocalOpt (unsigned)

def vertexCount (x : Leaf.Instance) : Nat := 2 ^ x.first.inputWidth

def vertexBits (x : Leaf.Instance) (v : Nat) : Bits := (Kuhn.writeSlot (x.first.inputs, v)).reverse

theorem vertexBits_length (x : Leaf.Instance) (v : Nat) :
    (vertexBits x v).length = x.first.inputWidth := by simp [vertexBits, Kuhn.writeSlot_eq, BooleanCircuit.inputWidth]

theorem unsigned_vertexBits {x : Leaf.Instance} {v : Nat} (inside : v < vertexCount x) :
    unsigned (vertexBits x v) = v := by
  rw [vertexBits, GridCoordinates.unsigned_reverse, Kuhn.writeSlot_eq, Kuhn.decodeSlot_encodeSlot]
  exact inside

theorem neighbor_position {x : Leaf.Instance} {v : Nat} {p : Port} {w : Bits}
    (valid : x.valid = true) (fit : v < vertexCount x) (edge : portNeighbor x (vertexBits x v) p = some w) :
    unsigned w < vertexCount x ∧ v ≠ unsigned w := by
  have width := portNeighbor_width valid edge
  refine ⟨by simpa only [vertexCount, width] using LocalOpt.unsigned_lt_pow w, ?_⟩
  intro same
  have words := LocalOpt.unsigned_injective_of_length_eq ((vertexBits_length x v).trans width.symm)
    ((unsigned_vertexBits fit).trans same)
  have adj := (portNeighbor_mem_iff x (vertexBits x v) w).mp (by cases p <;> simp_all)
  simp [words, Leaf.Instance.adjacent] at adj

/-- An isolated vertex closes its two ports with one route in its own lanes. -/
def isolatedRoutes (v : Nat) : List (List TilePoint) :=
  let out := vertexTile v .outbound
  let inc := vertexTile v .inbound
  let column := portColumn v .outbound
  [[out, (column, out.2), (column, inc.2), inc]]

def portRoutes (x : Leaf.Instance) (vertex : Nat) (p : Port) : List (List TilePoint) :=
  let input := vertexBits x vertex
  if (portNeighbor x input .outbound).isNone then isolatedRoutes vertex else routesAtPort x input p

def rowRoutes (x : Leaf.Instance) (row : Nat) : List (List TilePoint) :=
  let (_, v, p) := rowOwner (vertexCount x) row
  portRoutes x v p

theorem rowRoutes_antipodal (x : Leaf.Instance) (row : Nat) (inside : row < tileCount (vertexCount x)) :
    rowRoutes x (tileCount (vertexCount x)-1-row) = rowRoutes x row := by
  exact congrArg (fun owner : Nat × Port => portRoutes x owner.1 owner.2) (rowOwner_antipodal _ _ inside)

def columnRoutes (x : Leaf.Instance) (column : Nat) : List (List TilePoint) :=
  match columnOwner (vertexCount x) column with
  | none => []
  | some (v, p) => portRoutes x v p

/-- Wire profile at the shared seam of `(column,row)` and its right neighbor. -/
def horizontalProfile (x : Leaf.Instance) (column row : Nat) : Profile :=
  let routes := rowRoutes x row
  if crosses routes (crossesEast column row) then .negativeFirst
  else if crosses routes (crossesWest column row) then .positiveFirst else .empty

/-- Wire profile at the shared seam of `(column,row)` and the tile below it. -/
def verticalProfile (x : Leaf.Instance) (column row : Nat) : Profile :=
  let routes := columnRoutes x column
  if crosses routes (crossesSouth column row) then .positiveFirst
  else if crosses routes (crossesNorth column row) then .negativeFirst else .empty

def laneProfiles (x : Leaf.Instance) (column row : Nat) : WireProfiles :=
  ⟨if row == 0 then .empty else verticalProfile x column (row-1),
   horizontalProfile x column row,
   verticalProfile x column row,
   if column == 0 then .empty else horizontalProfile x (column-1) row⟩

@[simp] theorem laneProfiles_right_left (x : Leaf.Instance) (column row : Nat) :
    (laneProfiles x column row).right = (laneProfiles x (column+1) row).left := by simp [laneProfiles]

@[simp] theorem laneProfiles_bottom_top (x : Leaf.Instance) (column row : Nat) :
    (laneProfiles x column row).bottom = (laneProfiles x column (row+1)).top := by simp [laneProfiles]

theorem horizontalTiles_noComplement {x : Leaf.Instance} {column row : Nat} {a b : InteriorTile}
    (left : selectInterior (laneProfiles x column row) = some a)
    (right : selectInterior (laneProfiles x (column+1) row) = some b)
    (i j : Fin tileWidth) (forward : (i : Nat) ≤ (j : Nat)+1) (backward : (j : Nat) ≤ (i : Nat)+1) :
    (edgeLabel a.label .right i).opposite ≠ edgeLabel b.label .left j := by
  have first := selectInterior_correct left
  have second := selectInterior_correct right
  apply seam_noComplement (p := (laneProfiles x column row).right) _ _ i j forward backward
  · simpa only [first, WireProfiles.side] using a.hasProfiles .right
  · simpa only [second, WireProfiles.side, ← laneProfiles_right_left] using b.hasProfiles .left

theorem verticalTiles_noComplement {x : Leaf.Instance} {column row : Nat} {a b : InteriorTile}
    (above : selectInterior (laneProfiles x column row) = some a)
    (below : selectInterior (laneProfiles x column (row+1)) = some b)
    (i j : Fin tileWidth) (forward : (i : Nat) ≤ (j : Nat)+1) (backward : (j : Nat) ≤ (i : Nat)+1) :
    (edgeLabel a.label .bottom i).opposite ≠ edgeLabel b.label .top j := by
  have first := selectInterior_correct above
  have second := selectInterior_correct below
  apply seam_noComplement (p := (laneProfiles x column row).bottom) _ _ i j forward backward
  · simpa only [first, WireProfiles.side] using a.hasProfiles .bottom
  · simpa only [second, WireProfiles.side, ← laneProfiles_bottom_top] using b.hasProfiles .top

end TFNP.LeafToTwoDimensionalTucker
