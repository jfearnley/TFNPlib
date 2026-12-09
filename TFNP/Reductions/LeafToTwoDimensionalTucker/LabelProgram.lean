import TFNP.Data.GridCoordinates
import TFNP.Problems.Tucker
import TFNP.Reductions.LeafToTwoDimensionalTucker.GridBoundary

/-! # The labeling and decoding programs for the succinct Tucker square -/

namespace TFNP.LeafToTwoDimensionalTucker

open LocalOpt (unsigned)

def squareBounds (x : Leaf.Instance) : List Nat := [gridBound x, gridBound x]

def squareTicks (x : Leaf.Instance) : List Unit := GridCoordinates.slotTicks (squareBounds x)

def squareInputs (x : Leaf.Instance) : List Unit := squareTicks x ++ squareTicks x

def squareOutputs (_ : Leaf.Instance) : List Unit := [(), ()]

def squarePoint (x : Leaf.Instance) (p : Bits) : Nat × Nat :=
  let width := (squareTicks x).length
  (unsigned (p.take width), unsigned ((p.drop width).take width))

def labelBits (input : Leaf.Instance × Bits) : Bits :=
  let (x, p) := input
  let point := squarePoint x p
  (gridLabel x point.1 point.2).bits

def attachSquare (input : Leaf.Instance × BooleanCircuit) : Tucker.Instance :=
  ⟨squareBounds input.1, input.2⟩

def recover (input : Leaf.Instance × Tucker.Answer) : Leaf.Answer :=
  match input.2 with
  | .complementary p _ =>
    let x := input.1
    if x.valid then
      let row := (squarePoint x p).2
      .vertex (vertexBits x (rowOwner (vertexCount x) (row / tileWidth)).2.1)
    else .invalidInstance
  | _ => .invalidInstance

theorem labelBits_length (x : Leaf.Instance) (p : Bits) : (labelBits (x, p)).length = 2 := by
  change ((gridLabel x (squarePoint x p).1 (squarePoint x p).2).bits).length = 2
  cases gridLabel x (squarePoint x p).1 (squarePoint x p).2 <;> rfl

theorem squareTicks_length (x : Leaf.Instance) (c : BooleanCircuit) :
    (squareTicks x).length = (attachSquare (x, c)).slotWidth :=
  GridCoordinates.slotTicks_length _

theorem squareInputs_length (x : Leaf.Instance) (c : BooleanCircuit) :
    (squareInputs x).length = (attachSquare (x, c)).bounds.length * (attachSquare (x, c)).slotWidth := by
  simp only [squareInputs, List.length_append, squareTicks_length x c, attachSquare, squareBounds,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.two_mul]

theorem coordinates_squarePoint (x : Leaf.Instance) (c : BooleanCircuit) (p : Bits) :
    Tucker.coordinates (attachSquare (x, c)) p = [(squarePoint x p).1, (squarePoint x p).2] := by
  simp [Tucker.coordinates, attachSquare, squareBounds, squarePoint, squareTicks_length x c,
    show List.range 2 = [0, 1] by decide]

end TFNP.LeafToTwoDimensionalTucker
