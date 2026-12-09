import TFNP.Reductions.EndOfLineToStrongSperner.ColorRoutePorts
import TFNP.Reductions.EndOfLineToStrongSperner.SourceFaceColor
import TFNP.Reductions.EndOfLineToStrongSperner.StencilSeams

/-! # Decode the three-by-three charts used by the planar coloring -/

namespace TFNP.PlanarPath

def colorAddress (u : Nat) : Nat := (u+1)/3-1
def colorOffset (u : Nat) : Int := (u : Int)-(3*((u+1)/3) : Nat)

def colorVertex (p : GridPoint) : GridPoint := ⟨colorAddress p.x,colorAddress p.y⟩

def colorPorts (x : EndOfLine.Instance) (p : GridPoint) : Option Travel × Option Travel :=
  (colorEntrance x p,routeHeading (x,p,true))

theorem scaledPathColor_chart (x : EndOfLine.Instance) (p : GridPoint)
    (xLow : 2 ≤ p.x) (yLow : 2 ≤ p.y) (xHigh : p.x < planarSide x) (yHigh : p.y < planarSide x) :
    scaledPathColor (x,p) = stencilColor (colorPorts x (colorVertex p),colorOffset p.x,colorOffset p.y) := by
  let center : GridPoint := ⟨3*((p.x+1)/3),3*((p.y+1)/3)⟩
  have chart : gridChart p = (center,colorOffset p.x,colorOffset p.y) := rfl
  have noBoundary : sourceBoundaryColor x p = none := by
    simp [sourceBoundaryColor,show p.x ≠ 0 by omega,show p.x ≠ 1 by omega,show p.y ≠ 0 by omega,xHigh.ne,yHigh.ne]
  have notX : ¬ center.x < 3 := by change ¬ 3*((p.x+1)/3) < 3; omega
  have notY : ¬ center.y < 3 := by change ¬ 3*((p.y+1)/3) < 3; omega
  have atVertex : (⟨(center.x-3)/3,(center.y-3)/3⟩ : GridPoint) = colorVertex p := by
    apply (GridPoint.mk.injEq ..).mpr
    change (3*((p.x+1)/3)-3)/3 = (p.x+1)/3-1 ∧ (3*((p.y+1)/3)-3)/3 = (p.y+1)/3-1
    omega
  simp only [scaledPathColor,noBoundary,chart,notX,notY,decide_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]
  have xEq := congrArg GridPoint.x atVertex
  have yEq := congrArg GridPoint.y atVertex
  change (center.x-3)/3 = (colorVertex p).x at xEq
  change (center.y-3)/3 = (colorVertex p).y at yEq
  rw [atVertex,xEq,yEq]
  rfl

theorem colorCoord_step (u : Nat) (inside : 2 ≤ u) :
    (colorAddress (u+1) = colorAddress u ∧ -1 ≤ colorOffset u ∧ colorOffset u ≤ 0 ∧
      colorOffset (u+1) = colorOffset u+1) ∨
    (colorAddress (u+1) = colorAddress u+1 ∧ colorOffset u = 1 ∧ colorOffset (u+1) = -1) := by
  unfold colorAddress colorOffset
  omega

theorem colorPorts_turn (x : EndOfLine.Instance) (p : GridPoint) (i o : Travel)
    (enters : (colorPorts x p).1 = some i) (leaves : (colorPorts x p).2 = some o) : i.flip ≠ o :=
  colorPorts_no_reverse x p i o enters leaves

theorem colorPorts_forward (x : EndOfLine.Instance) (valid : x.valid = true) (l r : GridPoint) (d : Travel)
    (moves : d.move l = some r) : (colorPorts x l).2 = some d ↔ (colorPorts x r).1 = some d :=
  colorPorts_link x valid l r d moves

theorem colorPorts_backward (x : EndOfLine.Instance) (valid : x.valid = true) (l r : GridPoint) (d : Travel)
    (moves : d.move l = some r) : (colorPorts x l).1 = some d.flip ↔ (colorPorts x r).2 = some d.flip :=
  (colorPorts_link x valid r l d.flip (d.move_reverse l r moves)).symm

theorem stencil_corner_avoids_east (ports : Option Travel × Option Travel) (a b : Int)
    (hx : a ≠ 0) (hy : b ≠ 0) : stencilColor (ports,a,b) ≠ .east := by
  intro east
  rcases stencil_east_on_path ports.1 ports.2 a b east with ⟨atZero,_,_⟩ | ⟨i,_,dx,dy⟩ | ⟨o,_,dx,dy⟩
  · exact hx atZero
  · cases i <;> simp only [Travel.flip,Travel.dx,Travel.dy] at dx dy <;> first | exact hx dx.symm | exact hy dy.symm
  · cases o <;> simp only [Travel.dx,Travel.dy] at dx dy <;> first | exact hx dx.symm | exact hy dy.symm

end TFNP.PlanarPath
