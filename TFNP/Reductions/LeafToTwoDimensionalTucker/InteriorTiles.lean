import Mathlib.Data.Fin.Basic

/-!
# Interior tiles for the Leaf-to-Tucker layout

The tile width and the three-cell wire profiles follow Aisenberg, Bonet and
Buss, [2-D Tucker is PPA complete](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TuckerPPA/paper.pdf),
Figures 1, 9 and 10. The avoided crossing connects the two incoming sides to
the two outgoing sides while preserving the four edge profiles.
-/

namespace TFNP.LeafToTwoDimensionalTucker

inductive TileLabel where
  | environment | conductor | positive | negative
  deriving DecidableEq, BEq, Repr

def TileLabel.opposite : TileLabel → TileLabel
  | .environment => .conductor
  | .conductor => .environment
  | .positive => .negative
  | .negative => .positive

def TileLabel.reverseWire : TileLabel → TileLabel
  | .positive => .negative
  | .negative => .positive
  | label => label

abbrev Tile := Nat → Nat → TileLabel

def tileWidth : Nat := 13

def blank : Tile := fun _ _ => .environment

def straight : Tile := fun _ y =>
  match y with
  | 5 => .positive
  | 6 => .conductor
  | 7 => .negative
  | _ => .environment

/-- Entry at the bottom and exit at the right, with the positive insulator
on the left of the direction of travel. -/
def elbow : Tile := fun x y =>
  if (5 ≤ x && y == 5) || (x == 5 && 5 ≤ y) then .positive
  else if (6 ≤ x && y == 6) || (x == 6 && 6 ≤ y) then .conductor
  else if (7 ≤ x && y == 7) || (x == 7 && 7 ≤ y) then .negative
  else .environment

private def crossingRows : List (List Nat) :=
  [ [0,0,0,0,0,3,1,2,0,0,0,0,0]
  , [0,3,3,3,3,3,1,2,0,0,0,0,0]
  , [0,3,1,1,1,1,1,2,0,0,0,0,0]
  , [0,3,1,2,2,2,2,2,0,0,0,0,0]
  , [0,3,1,2,0,0,0,0,0,0,0,0,0]
  , [3,3,1,2,0,0,0,0,0,3,3,3,3]
  , [1,1,1,2,0,0,0,0,0,3,1,1,1]
  , [2,2,2,2,0,0,0,0,0,3,1,2,2]
  , [0,0,0,0,0,0,0,0,0,3,1,2,0]
  , [0,0,0,0,0,3,3,3,3,3,1,2,0]
  , [0,0,0,0,0,3,1,1,1,1,1,2,0]
  , [0,0,0,0,0,3,1,2,2,2,2,2,0]
  , [0,0,0,0,0,3,1,2,0,0,0,0,0] ]

def crossing : Tile := fun x y =>
  match ((crossingRows[y]?).getD [])[x]?.getD 0 with
  | 1 => .conductor
  | 2 => .positive
  | 3 => .negative
  | _ => .environment

def quarterTurn (tile : Tile) : Tile := fun x y => tile y (tileWidth - 1 - x)

def NoComplement (tile : Tile) : Prop :=
  ∀ x y a b : Fin tileWidth,
    (x : Nat) ≤ (a : Nat)+1 → (a : Nat) ≤ (x : Nat)+1 →
    (y : Nat) ≤ (b : Nat)+1 → (b : Nat) ≤ (y : Nat)+1 →
    (tile x y).opposite ≠ tile a b

theorem blank_noComplement : NoComplement blank := by
  intro x y a b _ _ _ _
  simp [blank, TileLabel.opposite]

def noComplementCheck (tile : Tile) : Bool :=
  (List.range tileWidth).all fun x => (List.range tileWidth).all fun y =>
    (List.range 3).all fun dx => (List.range 3).all fun dy =>
      let a := (x+dx)-1
      let b := (y+dy)-1
      if a < tileWidth && b < tileWidth then decide ((tile x y).opposite ≠ tile a b) else true

theorem noComplement_of_check {tile : Tile} (h : noComplementCheck tile = true) : NoComplement tile := by
  intro x y a b left right top bottom
  let dx := (a : Nat)+1-(x : Nat)
  let dy := (b : Nat)+1-(y : Nat)
  have dx_lt : dx < 3 := by unfold dx; omega
  have dy_lt : dy < 3 := by unfold dy; omega
  have xEq : ((x : Nat)+dx)-1 = (a : Nat) := by unfold dx; omega
  have yEq : ((y : Nat)+dy)-1 = (b : Nat) := by unfold dy; omega
  unfold noComplementCheck at h
  simp only [List.all_eq_true, List.mem_range] at h
  simpa only [xEq, yEq, a.isLt, b.isLt, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq]
    using h x x.isLt y y.isLt dx dx_lt dy dy_lt

theorem straight_noComplement : NoComplement straight := noComplement_of_check (by decide)
theorem elbow_noComplement : NoComplement elbow := noComplement_of_check (by decide)
theorem crossing_noComplement : NoComplement crossing := noComplement_of_check (by decide)

theorem quarterTurn_noComplement {tile : Tile} (h : NoComplement tile) : NoComplement (quarterTurn tile) := by
  intro x y a b left right top bottom
  let x' : Fin tileWidth := ⟨tileWidth - 1 - x, by have := x.isLt; omega⟩
  let a' : Fin tileWidth := ⟨tileWidth - 1 - a, by have := a.isLt; omega⟩
  change (tile y x').opposite ≠ tile b a'
  exact h y x' b a' top bottom (by dsimp [x', a']; omega) (by dsimp [x', a']; omega)

theorem reverseWire_noComplement {tile : Tile} (h : NoComplement tile) :
    NoComplement (fun x y => (tile x y).reverseWire) := by
  intro x y a b left right top bottom
  have safe := h x y a b left right top bottom
  cases hp : tile x y <;> cases hq : tile a b <;> simp_all [TileLabel.opposite, TileLabel.reverseWire]

/-- The edge profiles are read from left to right or from top to bottom. -/
inductive Profile where
  | empty | positiveFirst | negativeFirst
  deriving DecidableEq, BEq, Repr

def Profile.label : Profile → Nat → TileLabel
  | .empty, _ => .environment
  | .positiveFirst, i => straight 0 i
  | .negativeFirst, i => (straight 0 i).reverseWire

theorem Profile.noComplement (p : Profile) (i j : Fin tileWidth)
    (forward : (i : Nat) ≤ (j : Nat)+1) (backward : (j : Nat) ≤ (i : Nat)+1) :
    (p.label i).opposite ≠ p.label j := by
  let origin : Fin tileWidth := ⟨0, by decide⟩
  cases p with
  | empty => simp [Profile.label, TileLabel.opposite]
  | positiveFirst => exact straight_noComplement origin i origin j (by simp [origin]) (by simp [origin]) forward backward
  | negativeFirst =>
    exact reverseWire_noComplement straight_noComplement origin i origin j
      (by simp [origin]) (by simp [origin]) forward backward

inductive TileSide where
  | top | right | bottom | left
  deriving DecidableEq, BEq

def edgeLabel (tile : Tile) : TileSide → Nat → TileLabel
  | .top, i => tile i 0
  | .right, i => tile (tileWidth-1) i
  | .bottom, i => tile i (tileWidth-1)
  | .left, i => tile 0 i

def HasProfile (tile : Tile) (s : TileSide) (p : Profile) : Prop :=
  ∀ i : Fin tileWidth, edgeLabel tile s i = p.label i

theorem seam_noComplement {a b : Tile} {s t : TileSide} {p : Profile}
    (first : HasProfile a s p) (second : HasProfile b t p) (i j : Fin tileWidth)
    (forward : (i : Nat) ≤ (j : Nat)+1) (backward : (j : Nat) ≤ (i : Nat)+1) :
    (edgeLabel a s i).opposite ≠ edgeLabel b t j := by
  rw [first i, second j]
  exact p.noComplement i j forward backward

theorem blank_profile (s : TileSide) : HasProfile blank s .empty := by
  unfold HasProfile
  cases s <;> decide

theorem straight_profile (s : TileSide) : HasProfile straight s
    (match s with | .left | .right => .positiveFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem elbow_profile (s : TileSide) : HasProfile elbow s
    (match s with | .bottom | .right => .positiveFirst | _ => .empty) := by
  unfold HasProfile
  cases s <;> decide

theorem crossing_profile (s : TileSide) : HasProfile crossing s .negativeFirst := by
  unfold HasProfile
  cases s <;> decide

end TFNP.LeafToTwoDimensionalTucker
