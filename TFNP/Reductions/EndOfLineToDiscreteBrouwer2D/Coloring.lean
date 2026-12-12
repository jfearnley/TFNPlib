import TFNP.Problems.DiscreteBrouwer2D.Coordinates
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarPathColor
import TFNP.Reductions.EndOfLineToStrongSperner.IndexedLine

/-!
# Embed the planar EndOfLine coloring in a binary square grid

The planar grid already has the required three-color boundary. Extend it
to a power-of-two side by clamping each coordinate at the old top edge.
A cell with a collapsed row or column has at most two colors.
-/

namespace TFNP.EndOfLineToDiscreteBrouwer2D

open Kuhn PlanarPath DiscreteBrouwer2D

def axis (x : EndOfLine.Instance) : List Unit :=
  x.successor.inputs ++ x.successor.inputs ++ [(), (), (), (), (), (), ()]

theorem top_in_grid (x : EndOfLine.Instance) : planarSide x < 2^(axis x).length := by
  let v := vertexCount x
  have h1 : 1 ≤ v := by
    dsimp [v]
    rw [vertexCount_eq]
    exact Nat.one_le_pow _ _ (by decide)
  have h2 : (v+1)*(v+1) ≤ (2*v)*(2*v) := by
    apply Nat.mul_le_mul <;> omega
  change 20*(v+1)*(v+1) < 2^(axis x).length
  have size : 2^(axis x).length = 128*v*v := by
    simp only [axis, List.length_append, BooleanCircuit.inputWidth, List.length_cons,
      List.length_nil, pow_add, v, vertexCount_eq]
    ring
  rw [size]
  have h3 : 0 < v*v := by positivity
  nlinarith

def Color.ofPlanar : BrouwerColor → Color
  | .north => .north
  | .east => .east
  | .negative => .southwest

def Color.bits : Color → Bits
  | .north => [true, false]
  | .east => [false, true]
  | .southwest => [false, false]

def clamp (x : EndOfLine.Instance) (p : Point) : GridPoint :=
  ⟨min (readSlot p.x) (planarSide x), min (readSlot p.y) (planarSide x)⟩

def planarLabel (input : EndOfLine.Instance × Bits) : Bits :=
  let (x, w) := input
  let width := (axis x).length
  let p : Point := ⟨w.take width, w.drop width⟩
  Color.bits (Color.ofPlanar (scaledPathColor (x, clamp x p)))

theorem planarLabel_length (input : EndOfLine.Instance × Bits) :
    (planarLabel input).length = 2 := by
  rcases input with ⟨x, w⟩
  change (Color.bits (Color.ofPlanar
    (scaledPathColor (x, clamp x ⟨w.take (axis x).length, w.drop (axis x).length⟩)))).length = 2
  cases scaledPathColor (x, clamp x ⟨w.take (axis x).length, w.drop (axis x).length⟩) <;> rfl

/-- Synthesis supplies a circuit for the two-bit color of the clamped point.
The public problem's boundary override agrees with this circuit. -/
theorem color_eq (x : EndOfLine.Instance) (g : DiscreteBrouwer2D.Instance)
    (width : g.axis = axis x) (p : Point)
    (hx : p.x.length = g.axis.length) (hy : p.y.length = g.axis.length)
    (eval : g.coloring.eval (p.x ++ p.y) = planarLabel (x, p.x ++ p.y)) :
    g.color p = Color.ofPlanar (scaledPathColor (x, clamp x p)) := by
  have px := (allFalse_iff p.x)
  have py := (allFalse_iff p.y)
  have mx := (allTrue_iff p.x)
  have my := (allTrue_iff p.y)
  have hside : 0 < planarSide x := by unfold planarSide; positivity
  have htop := top_in_grid x
  have eval' : g.coloring.eval (p.x ++ p.y) =
      Color.bits (Color.ofPlanar (scaledPathColor (x, clamp x p))) := by
    rw [eval]
    have ew : (axis x).length = p.x.length := by rw [← width, hx]
    simp only [planarLabel, ew, List.take_left, List.drop_left]
  unfold Instance.color
  split
  · rename_i zeroY
    have y := py.mp zeroY
    simp only [clamp, readSlot_eq, y, Nat.zero_min]
    rw [scaledPathColor_bottom]
    rfl
  · rename_i notZeroY
    have y : 0 < decodeSlot p.y := Nat.pos_of_ne_zero (fun z => notZeroY (py.mpr z))
    split
    · rename_i zeroX
      have x0 := px.mp zeroX
      simp only [clamp, readSlot_eq, x0, Nat.zero_min]
      rw [scaledPathColor_left _ _ (lt_min y hside)]
      rfl
    · rename_i notZeroX
      have xpos : 0 < decodeSlot p.x := Nat.pos_of_ne_zero (fun z => notZeroX (px.mpr z))
      split
      · rename_i outer
        simp only [Bool.or_eq_true] at outer
        rcases outer with right | top
        · have eq := mx.mp right
          rw [hx, width] at eq
          have clamped : min (decodeSlot p.x) (planarSide x) = planarSide x :=
            min_eq_right (by omega)
          simp only [clamp, readSlot_eq, clamped]
          rw [scaledPathColor_right _ _ (lt_min y hside)]
          rfl
        · have eq := my.mp top
          rw [hy, width] at eq
          have clamped : min (decodeSlot p.y) (planarSide x) = planarSide x :=
            min_eq_right (by omega)
          simp only [clamp, readSlot_eq, clamped]
          rw [scaledPathColor_top _ _ (lt_min xpos hside)]
          rfl
      · rw [eval']
        cases scaledPathColor (x, clamp x p) <;> rfl

ptime_compile axis
ptime_compile planarLabel

end TFNP.EndOfLineToDiscreteBrouwer2D
