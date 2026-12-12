import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

/-! # Executable labeling of the padded grid in big-endian wire order -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

open DiscreteBrouwer2D Kuhn

def colorBits : Color → Bits
  | .north => [true, false]
  | .east => [false, true]
  | .southwest => [false, false]

def label (input : DiscreteBrouwer2D.Instance × Bits) : Bits :=
  let (g, wires) := input
  let width := (axis g).length
  let x := readSlot (wires.take width).reverse
  let y := readSlot (wires.drop width).reverse
  colorBits (color g x y)

theorem label_length (input : DiscreteBrouwer2D.Instance × Bits) :
    (label input).length = 2 := by
  rcases input with ⟨g, w⟩
  change (colorBits (color g (readSlot (w.take (axis g).length).reverse)
    (readSlot (w.drop (axis g).length).reverse))).length = 2
  cases color g (readSlot (w.take (axis g).length).reverse) (readSlot (w.drop (axis g).length).reverse) <;>
    rfl

theorem label_encoded (g : DiscreteBrouwer2D.Instance) (x y : Nat)
    (hx : x < 2^(axis g).length) (hy : y < 2^(axis g).length) :
    label (g, (encodeSlot (axis g).length x).reverse ++ (encodeSlot (axis g).length y).reverse) =
      colorBits (color g x y) := by
  let left := (encodeSlot (axis g).length x).reverse
  let right := (encodeSlot (axis g).length y).reverse
  have take : (left ++ right).take (axis g).length = left := by
    simpa only [left, List.length_reverse, encodeSlot_length] using
      (List.take_left (l₁ := left) (l₂ := right))
  have drop : (left ++ right).drop (axis g).length = right := by
    simpa only [left, List.length_reverse, encodeSlot_length] using
      (List.drop_left (l₁ := left) (l₂ := right))
  change colorBits (color g (readSlot ((left ++ right).take (axis g).length).reverse)
    (readSlot ((left ++ right).drop (axis g).length).reverse)) = _
  rw [take, drop]
  simp only [left, right, List.reverse_reverse, readSlot_eq]
  rw [decodeSlot_encodeSlot _ _ hx, decodeSlot_encodeSlot _ _ hy]

ptime_compile label

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid
