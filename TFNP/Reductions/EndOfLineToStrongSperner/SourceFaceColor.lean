import TFNP.Reductions.EndOfLineToStrongSperner.PlanarPathColor

/-! # No trichromatic square lies on the left or bottom face -/

namespace TFNP.PlanarPath

def squareColors (x : EndOfLine.Instance) (b : GridPoint) : List BrouwerColor :=
  [scaledPathColor (x,b),scaledPathColor (x,⟨b.x+1,b.y⟩),
    scaledPathColor (x,⟨b.x,b.y+1⟩),scaledPathColor (x,⟨b.x+1,b.y+1⟩)]

theorem wideSide (x : EndOfLine.Instance) : 4 < planarSide x := by
  let n := vertexCount x
  change 4 < 20*(n+1)*(n+1)
  nlinarith

theorem cableColumn (x : EndOfLine.Instance) (y : Nat) (inside : y < planarSide x) :
    scaledPathColor (x,⟨1,y⟩) = if y < 3 then .north else if y = 3 then .east else .negative := by
  have side := wideSide x
  by_cases atZero : y = 0
  · subst y
    exact scaledPathColor_bottom x 1
  · by_cases small : y < 3
    · have other : y ≠ 3 := by omega
      simp [scaledPathColor,sourceBoundaryColor,atZero,show 1 ≠ planarSide x by omega,inside.ne,other,small]
    · simp [scaledPathColor,sourceBoundaryColor,atZero,show 1 ≠ planarSide x by omega,inside.ne,small]

theorem cableColumn_upper (x : EndOfLine.Instance) (y : Nat) (high : 3 < y) :
    scaledPathColor (x,⟨1,y⟩) = .negative := by
  have side := wideSide x
  by_cases face : y = planarSide x
  · subst y
    exact scaledPathColor_top x 1 (by decide)
  · simp [scaledPathColor,sourceBoundaryColor,show y ≠ 0 by omega,show 1 ≠ planarSide x by omega,
      face,show y ≠ 3 by omega,show ¬ y < 3 by omega]

theorem squareColors_left (x : EndOfLine.Instance) (y : Nat) : ¬ touchesAllColors (squareColors x ⟨0,y⟩) := by
  have side := wideSide x
  have early : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ 3 < y := by omega
  rcases early with rfl | rfl | rfl | rfl | later
  · simp [squareColors,scaledPathColor_bottom,scaledPathColor_left,cableColumn x 1 (by omega),touchesAllColors]
  · simp [squareColors,scaledPathColor_left,cableColumn,show 1 < planarSide x by omega,
      show 2 < planarSide x by omega,touchesAllColors]
  · simp [squareColors,scaledPathColor_left,cableColumn,show 2 < planarSide x by omega,
      show 3 < planarSide x by omega,touchesAllColors]
  · simp [squareColors,scaledPathColor_left,cableColumn,show 3 < planarSide x by omega,
      cableColumn_upper x 4 (by decide),touchesAllColors]
  · simp [squareColors,scaledPathColor_left,show 0 < y by omega,cableColumn_upper x y later,
      cableColumn_upper x (y+1) (by omega),touchesAllColors]

theorem rowOne_empty (x : EndOfLine.Instance) (u : Nat) (afterCable : 1 < u) :
    scaledPathColor (x,⟨u,1⟩) = .negative := by
  have side := wideSide x
  by_cases face : u = planarSide x
  · subst u
    exact scaledPathColor_right x 1 (by decide)
  · have chart : (gridChart ⟨u,1⟩).1.y = 0 := by
      change 3*((1+1)/3) = 0
      decide
    unfold scaledPathColor sourceBoundaryColor
    simp only [beq_eq_false_iff_ne.mpr (show u ≠ 0 by omega),beq_eq_false_iff_ne.mpr face,
      beq_eq_false_iff_ne.mpr (show 1 ≠ planarSide x by omega),beq_eq_false_iff_ne.mpr (show u ≠ 1 by omega),
      Bool.false_eq_true,Bool.false_or,↓reduceIte]
    change (if (gridChart ⟨u,1⟩).1.x < 3 || (gridChart ⟨u,1⟩).1.y < 3 then _ else _) = _
    simp [chart]

theorem squareColors_bottom (x : EndOfLine.Instance) (u : Nat) : ¬ touchesAllColors (squareColors x ⟨u,0⟩) := by
  by_cases zero : u = 0
  · subst u
    exact squareColors_left x 0
  · by_cases one : u = 1
    · subst u
      have wide := wideSide x
      simp [squareColors,scaledPathColor_bottom,cableColumn x 1 (by omega),rowOne_empty x 2 (by decide),touchesAllColors]
    · have after : 1 < u := by omega
      simp [squareColors,scaledPathColor_bottom,rowOne_empty x u after,rowOne_empty x (u+1) (by omega),touchesAllColors]

end TFNP.PlanarPath
