import TFNP.Problems.DiscreteBrouwer2D.Coordinates
import TFNP.Data.BinaryMagnitude

/-!
# Thicken the grid boundary by clamping an embedded copy

For a source side `n = 2^w`, the new side is `4 * n`. An integer
coordinate `z` maps to `min (z - n) (n - 1)`. A trichromatic unit square
cannot have a collapsed row or column. Its lower-left coordinate
therefore recovers a unit square of the source.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

open DiscreteBrouwer2D Kuhn LinearFixpoint

def axis (g : Instance) : List Unit := g.axis ++ [(), ()]

def side (g : Instance) : Nat := powerFor (2, g.axis)

theorem side_eq (g : Instance) : side g = 2^g.axis.length := powerFor_eq ..

@[simp] theorem side_pos (g : Instance) : 0 < side g := by
  rw [side_eq]
  positivity

theorem paddedSide (g : Instance) : 2^(axis g).length = 4 * side g := by
  simp only [axis, side_eq, List.length_append, List.length_cons, List.length_nil, pow_add]
  ring

def project (side z : Nat) : Nat := min (z - side) (side - 1)

def point (g : Instance) (x y : Nat) : Point :=
  ⟨writeSlot (g.axis, project (side g) x), writeSlot (g.axis, project (side g) y)⟩

def color (g : Instance) (x y : Nat) : Color := g.color (point g x y)

theorem index_in_side (g : Instance) (z : Nat) : project (side g) z < side g :=
  (min_le_right ..).trans_lt (by have := side_pos g; omega)

theorem project_eq_or_succ (n z : Nat) :
    project n (z + 1) = project n z ∨ project n (z + 1) = project n z + 1 := by
  unfold project
  omega

private theorem decode_project (g : Instance) (z : Nat) :
    decodeSlot (writeSlot (g.axis, project (side g) z)) = project (side g) z := by
  rw [writeSlot_eq, decodeSlot_encodeSlot]
  rw [← side_eq]
  exact index_in_side g z

theorem color_bottom (g : Instance) (x y : Nat) (low : y ≤ side g) : color g x y = .north := by
  unfold color Instance.color
  have bottom : (point g x y).y.all (! ·) = true := by
    apply (allFalse_iff _).mpr
    rw [point, decode_project, project, Nat.sub_eq_zero_of_le low, Nat.zero_min]
  simp only [bottom, ↓reduceIte]

theorem color_left_not_southwest (g : Instance) (x y : Nat) (low : x ≤ side g) :
    color g x y ≠ .southwest := by
  unfold color Instance.color
  have left : (point g x y).x.all (! ·) = true := by
    apply (allFalse_iff _).mpr
    rw [point, decode_project, project, Nat.sub_eq_zero_of_le low, Nat.zero_min]
  simp only [left, ↓reduceIte]
  split <;> decide

theorem color_top_not_north (g : Instance) (x y : Nat)
    (width : 0 < g.axis.length) (top : 2 * side g - 1 ≤ y) :
    color g x y ≠ .north := by
  have nontrivial : 1 < side g := by
    rw [side_eq]
    exact one_lt_pow₀ (by decide) width.ne'
  have hside : 0 < side g := side_pos g
  have eq : project (side g) y = side g - 1 := min_eq_right (by omega)
  have upper : (point g x y).y.all id = true := by
    apply (allTrue_iff _).mpr
    change decodeSlot (writeSlot (g.axis, project (side g) y)) + 1 =
      2^(writeSlot (g.axis, project (side g) y)).length
    rw [decode_project, eq, writeSlot_eq, encodeSlot_length, ← side_eq]
    omega
  have notBottom : (point g x y).y.all (! ·) = false := by
    by_contra! wrong
    have b : (point g x y).y.all (! ·) = true := by simpa using wrong
    have contradiction := (allFalse_iff _).mp b
    change decodeSlot (writeSlot (g.axis, project (side g) y)) = 0 at contradiction
    rw [decode_project, eq] at contradiction
    omega
  unfold color Instance.color
  simp only [notBottom, Bool.false_eq_true, ↓reduceIte, upper, Bool.or_true]
  split <;> decide

theorem color_right_not_east (g : Instance) (x y : Nat)
    (width : 0 < g.axis.length) (right : 2 * side g - 1 ≤ x) :
    color g x y ≠ .east := by
  have nontrivial : 1 < side g := by
    rw [side_eq]
    exact one_lt_pow₀ (by decide) width.ne'
  have hside : 0 < side g := side_pos g
  have eq : project (side g) x = side g - 1 := min_eq_right (by omega)
  have upper : (point g x y).x.all id = true := by
    apply (allTrue_iff _).mpr
    change decodeSlot (writeSlot (g.axis, project (side g) x)) + 1 =
      2^(writeSlot (g.axis, project (side g) x)).length
    rw [decode_project, eq, writeSlot_eq, encodeSlot_length, ← side_eq]
    omega
  have notLeft : (point g x y).x.all (! ·) = false := by
    by_contra! wrong
    have b : (point g x y).x.all (! ·) = true := by simpa using wrong
    have contradiction := (allFalse_iff _).mp b
    change decodeSlot (writeSlot (g.axis, project (side g) x)) = 0 at contradiction
    rw [decode_project, eq] at contradiction
    omega
  unfold color Instance.color
  simp only [notLeft, Bool.false_eq_true, ↓reduceIte, upper, Bool.true_or]
  split <;> decide

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid
