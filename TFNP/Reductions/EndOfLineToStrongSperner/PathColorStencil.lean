import TFNP.Reductions.EndOfLineToStrongSperner.BrouwerInterpolation

/-!
# The displacement coloring around an oriented grid path

Use the east color on the path, the north color to its right, and the
negative color as the background. The local chart contains the path
point at its origin and the first unit of each incident edge.

## References

Chen and Deng, §5 of
[On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/download/),
color an oriented path and one side of its one-cell neighborhood.
-/

namespace TFNP.PlanarPath

open PTime.Encoding

inductive Travel where
  | east
  | north
  | west
  | south
  deriving DecidableEq, Repr, BinaryEncoding

def Travel.dx : Travel → Int
  | .east => 1
  | .west => -1
  | _ => 0

def Travel.dy : Travel → Int
  | .north => 1
  | .south => -1
  | _ => 0

def Travel.flip : Travel → Travel
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

def Travel.det (heading : Travel) (a b : Int) : Int := heading.dx*b-heading.dy*a

def Travel.matches (heading : Travel) (a b : Int) : Bool :=
  heading.dx == a && heading.dy == b

def stencilColor (input : (Option Travel × Option Travel) × Int × Int) : BrouwerColor :=
  let ((incoming,outgoing),a,b) := input
  let inRay := incoming.any fun heading => heading.flip.matches a b
  let outRay := outgoing.any fun heading => heading.matches a b
  if inRay || outRay || ((a == 0 && b == 0) && (incoming.isSome || outgoing.isSome)) then .east
  else
    let side :=
      match incoming,outgoing with
      | some u,some v =>
        if u.det v.dx v.dy < 0 then u.det a b < 0 && v.det a b < 0
        else u.det a b < 0 || v.det a b < 0
      | some u,none | none,some u => decide (u.det a b < 0)
      | none,none => false
    if side then .north else .negative

def touchesAllColors (colors : List BrouwerColor) : Prop :=
  .east ∈ colors ∧ .north ∈ colors ∧ .negative ∈ colors

private def stencilColors (i o : Travel) (a b : Int) : List BrouwerColor :=
  [stencilColor ((some i,some o),a,b),stencilColor ((some i,some o),a+1,b),
    stencilColor ((some i,some o),a,b+1),stencilColor ((some i,some o),a+1,b+1)]

theorem stencil_square (i o : Travel) (noReverse : i.flip ≠ o)
    (a b : Int) (left : -1 ≤ a ∧ a ≤ 0) (bottom : -1 ≤ b ∧ b ≤ 0) :
    ¬ touchesAllColors (stencilColors i o a b) := by
  unfold touchesAllColors
  have aa : a = -1 ∨ a = 0 := by omega
  have bb : b = -1 ∨ b = 0 := by omega
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> cases i <;> cases o <;>
    first | exact False.elim (noReverse rfl) | decide

def lineSide (u : Int) : BrouwerColor :=
  if u = 0 then .east else if u < 0 then .north else .negative

theorem stencil_outbound (incoming outgoing : Travel) (noReverse : incoming.flip ≠ outgoing)
    (offset : Int) (small : -1 ≤ offset ∧ offset ≤ 1) :
    stencilColor ((some incoming,some outgoing),outgoing.dx-offset*outgoing.dy,
      outgoing.dy+offset*outgoing.dx) = lineSide offset := by
  have casesOffset : offset = -1 ∨ offset = 0 ∨ offset = 1 := by omega
  rcases casesOffset with rfl | rfl | rfl <;> cases incoming <;> cases outgoing <;>
    first | exact False.elim (noReverse rfl) | decide

theorem stencil_inbound (incoming outgoing : Travel) (noReverse : incoming.flip ≠ outgoing)
    (offset : Int) (small : -1 ≤ offset ∧ offset ≤ 1) :
    stencilColor ((some incoming,some outgoing),-incoming.dx-offset*incoming.dy,
      -incoming.dy+offset*incoming.dx) = lineSide offset := by
  have casesOffset : offset = -1 ∨ offset = 0 ∨ offset = 1 := by omega
  rcases casesOffset with rfl | rfl | rfl <;> cases incoming <;> cases outgoing <;>
    first | exact False.elim (noReverse rfl) | decide

ptime_compile stencilColor

end TFNP.PlanarPath
