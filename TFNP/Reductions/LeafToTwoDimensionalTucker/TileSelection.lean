import TFNP.Reductions.LeafToTwoDimensionalTucker.VertexTiles

/-! # Selecting an interior tile from its four incident wire profiles -/

namespace TFNP.LeafToTwoDimensionalTucker

deriving instance ReflBEq, LawfulBEq for Profile

structure WireProfiles where
  top : Profile
  right : Profile
  bottom : Profile
  left : Profile
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def WireProfiles.side (p : WireProfiles) : TileSide → Profile
  | .top => p.top
  | .right => p.right
  | .bottom => p.bottom
  | .left => p.left

def Profile.reverse : Profile → Profile
  | .empty => .empty
  | .positiveFirst => .negativeFirst
  | .negativeFirst => .positiveFirst

def WireProfiles.quarterTurn (p : WireProfiles) : WireProfiles :=
  ⟨p.left.reverse, p.top, p.right.reverse, p.bottom⟩

def WireProfiles.reverseWire (p : WireProfiles) : WireProfiles :=
  ⟨p.top.reverse, p.right.reverse, p.bottom.reverse, p.left.reverse⟩

theorem Profile.reversed_label (p : Profile) : ∀ i : Fin tileWidth, p.reverse.label i = p.label (flipOffset i) := by
  cases p <;> decide

theorem Profile.reversed_wire_label (p : Profile) : ∀ i : Fin tileWidth, p.reverse.label i = (p.label i).reverseWire := by
  cases p <;> decide

theorem profiles_quarterTurn {tile : Tile} {p : WireProfiles}
    (profiles : ∀ s, HasProfile tile s (p.side s)) (s : TileSide) :
    HasProfile (quarterTurn tile) s (p.quarterTurn.side s) := by
  intro i
  cases s with
  | top =>
    change edgeLabel tile .left (flipOffset i) = p.left.reverse.label i
    rw [p.left.reversed_label]
    exact profiles .left (flipOffset i)
  | right =>
    change tile i (tileWidth-1-(tileWidth-1)) = p.top.label i
    simpa only [edgeLabel, WireProfiles.side, Nat.sub_self] using profiles .top i
  | bottom =>
    change edgeLabel tile .right (flipOffset i) = p.right.reverse.label i
    rw [p.right.reversed_label]
    exact profiles .right (flipOffset i)
  | left =>
    change tile i (tileWidth-1-0) = p.bottom.label i
    exact profiles .bottom i

theorem profiles_reverseWire {tile : Tile} {p : WireProfiles}
    (profiles : ∀ s, HasProfile tile s (p.side s)) (s : TileSide) :
    HasProfile (fun x y => (tile x y).reverseWire) s (p.reverseWire.side s) := by
  intro i
  cases s <;> simp only [edgeLabel, WireProfiles.side, WireProfiles.reverseWire, Profile.reversed_wire_label]
  · exact congrArg TileLabel.reverseWire (profiles .top i)
  · exact congrArg TileLabel.reverseWire (profiles .right i)
  · exact congrArg TileLabel.reverseWire (profiles .bottom i)
  · exact congrArg TileLabel.reverseWire (profiles .left i)

inductive InteriorTile where
  | empty
  | straight
  | elbow
  | crossing
  | quarterTurn (tile : InteriorTile)
  | reverseWire (tile : InteriorTile)
  deriving DecidableEq, BEq

def InteriorTile.label (tile : InteriorTile) (x y : Nat) : TileLabel :=
  match tile with
  | .empty => blank x y
  | .straight => LeafToTwoDimensionalTucker.straight x y
  | .elbow => LeafToTwoDimensionalTucker.elbow x y
  | .crossing => LeafToTwoDimensionalTucker.crossing x y
  | .quarterTurn tile => tile.label y (tileWidth - 1 - x)
  | .reverseWire tile => (tile.label x y).reverseWire

def InteriorTile.profiles : InteriorTile → WireProfiles
  | .empty => ⟨.empty, .empty, .empty, .empty⟩
  | .straight => ⟨.empty, .positiveFirst, .empty, .positiveFirst⟩
  | .elbow => ⟨.empty, .positiveFirst, .positiveFirst, .empty⟩
  | .crossing => ⟨.negativeFirst, .negativeFirst, .negativeFirst, .negativeFirst⟩
  | .quarterTurn tile => tile.profiles.quarterTurn
  | .reverseWire tile => tile.profiles.reverseWire

theorem InteriorTile.noComplement (tile : InteriorTile) : NoComplement tile.label := by
  induction tile with
  | empty => exact blank_noComplement
  | straight => exact straight_noComplement
  | elbow => exact elbow_noComplement
  | crossing => exact crossing_noComplement
  | quarterTurn _ ih => exact quarterTurn_noComplement ih
  | reverseWire _ ih => exact reverseWire_noComplement ih

theorem InteriorTile.hasProfiles (tile : InteriorTile) (s : TileSide) : HasProfile tile.label s (tile.profiles.side s) := by
  induction tile generalizing s with
  | empty => cases s <;> exact blank_profile _
  | straight => cases s <;> exact straight_profile _
  | elbow => cases s <;> exact elbow_profile _
  | crossing => cases s <;> exact crossing_profile _
  | quarterTurn _ ih => exact profiles_quarterTurn ih s
  | reverseWire _ ih => exact profiles_reverseWire ih s

private def orientations (tile : InteriorTile) : List InteriorTile :=
  [tile, .quarterTurn tile, .quarterTurn (.quarterTurn tile), .quarterTurn (.quarterTurn (.quarterTurn tile))]

def interiorTiles : List InteriorTile := .empty ::
  orientations .straight ++ orientations .elbow ++ orientations (.reverseWire .elbow) ++ orientations .crossing

def selectInterior (p : WireProfiles) : Option InteriorTile := interiorTiles.find? fun t => t.profiles == p

theorem selectInterior_correct {p : WireProfiles} {tile : InteriorTile} (select : selectInterior p = some tile) :
    tile.profiles = p := by
  have test := List.find?_some select
  simpa only [beq_iff_eq] using test

def WireProfiles.admissible (p : WireProfiles) : Bool :=
  let incoming := [p.top == .positiveFirst, p.bottom == .negativeFirst,
    p.left == .negativeFirst, p.right == .positiveFirst].count true
  let outgoing := [p.top == .negativeFirst, p.bottom == .positiveFirst,
    p.left == .positiveFirst, p.right == .negativeFirst].count true
  incoming == outgoing && (incoming ≤ 1 || (p.top == p.bottom && p.left == p.right))

theorem selectInterior_exists (p : WireProfiles) : p.admissible = true → (selectInterior p).isSome = true := by
  obtain ⟨top, right, bottom, left⟩ := p
  cases top <;> cases right <;> cases bottom <;> cases left <;> decide

end TFNP.LeafToTwoDimensionalTucker
