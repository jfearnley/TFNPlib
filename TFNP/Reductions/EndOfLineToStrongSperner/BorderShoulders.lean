import TFNP.Reductions.EndOfLineToStrongSperner.ColorCharts

/-! # The first interior row and the source cable cannot create a trichromatic square -/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)

theorem rowTwo_avoids_east (x : EndOfLine.Instance) (u : Nat) (xLow : 2 ≤ u) (xHigh : u ≤ planarSide x) :
    scaledPathColor (x,⟨u,2⟩) ≠ .east := by
  by_cases atFace : u = planarSide x
  · simp [atFace,scaledPathColor_right]
  · intro painted
    have h : u < planarSide x := lt_of_le_of_ne xHigh atFace
    have side := wideSide x
    have row : 2 < planarSide x := by omega
    rw [scaledPathColor_chart x ⟨u,2⟩ xLow (show (2 : Nat) ≤ 2 from le_rfl) h row] at painted
    let v : GridPoint := ⟨colorAddress u,0⟩
    have atVertex : colorVertex ⟨u,2⟩ = v := by
      change GridPoint.mk (colorAddress u) (colorAddress 2) = GridPoint.mk (colorAddress u) 0
      rw [show colorAddress 2 = 0 by decide]
    rw [atVertex] at painted
    change stencilColor (colorPorts x v,colorOffset u,colorOffset 2) = .east at painted
    rw [show colorOffset 2 = -1 by decide] at painted
    have onArm := (paintedOnRay (colorPorts x v) .south (colorOffset u) (by
      simpa [Travel.dx,Travel.dy] using painted)).2
    rcases onArm with enters | leaves
    · change colorEntrance x v = some .north at enters
      by_cases origin : v = base 0
      · rw [origin] at enters
        cases enters
      · rw [colorEntrance_eq x v origin] at enters
        exact routeHeading_bottom_in x (colorAddress u) enters
    · exact routeHeading_bottom_out x (colorAddress u) leaves

theorem colTwo_east_at_cable (x : EndOfLine.Instance) (y : Nat) (low : 2 ≤ y) (high : y ≤ planarSide x)
    (east : scaledPathColor (x,⟨2,y⟩) = .east) : y = 3 := by
  have side := wideSide x
  by_cases face : y = planarSide x
  · simp [face,scaledPathColor_top] at east
  · have inside : y < planarSide x := lt_of_le_of_ne high face
    have col : 2 < planarSide x := by omega
    rw [scaledPathColor_chart x ⟨2,y⟩ (show (2 : Nat) ≤ 2 from le_rfl) low col inside] at east
    let v : GridPoint := ⟨0,colorAddress y⟩
    have atVertex : colorVertex ⟨2,y⟩ = v := by
      change GridPoint.mk (colorAddress 2) (colorAddress y) = GridPoint.mk 0 (colorAddress y)
      rw [show colorAddress 2 = 0 by decide]
    rw [atVertex] at east
    change stencilColor (colorPorts x v,colorOffset 2,colorOffset y) = .east at east
    rw [show colorOffset 2 = -1 by decide] at east
    obtain ⟨perpendicular,atArm⟩ := paintedOnRay (colorPorts x v) .west (-colorOffset y) (by
      simpa [Travel.dx,Travel.dy] using east)
    rcases atArm with enters | leaves
    · change colorEntrance x v = some .east at enters
      by_cases origin : v = base 0
      · have index := congrArg GridPoint.y origin
        change colorAddress y = 0 at index
        unfold colorAddress at index
        unfold colorOffset at perpendicular
        omega
      · rw [colorEntrance_eq x v origin] at enters
        exact (routeHeading_left_in x (colorAddress y) enters).elim
    · exact (routeHeading_left_out x (colorAddress y) leaves).elim

theorem squareColors_bottom_shoulder (x : EndOfLine.Instance) (u : Nat) (left : 1 ≤ u)
    (inside : u+1 ≤ planarSide x) : ¬ touchesAllColors (squareColors x ⟨u,1⟩) := by
  have side := wideSide x
  intro triple
  have east := triple.1
  by_cases cable : u = 1
  · subst u
    simp only [squareColors,cableColumn x 1 (by omega),cableColumn x 2 (by omega),rowOne_empty x 2 (by decide),
      List.mem_cons,List.not_mem_nil,or_false] at east
    rcases east with eq | eq | eq | eq
    · contradiction
    · contradiction
    · contradiction
    · exact rowTwo_avoids_east x 2 (by decide) inside eq.symm
  · have low : 2 ≤ u := by omega
    rw [show squareColors x ⟨u,1⟩ = [scaledPathColor (x,⟨u,1⟩),scaledPathColor (x,⟨u+1,1⟩),
      scaledPathColor (x,⟨u,2⟩),scaledPathColor (x,⟨u+1,2⟩)] from rfl] at east
    rw [rowOne_empty x u (by omega),rowOne_empty x (u+1) (by omega)] at east
    simp only [List.mem_cons,List.not_mem_nil,or_false] at east
    rcases east with eq | eq | eq | eq
    · contradiction
    · contradiction
    · exact rowTwo_avoids_east x u low (by omega) eq.symm
    · exact rowTwo_avoids_east x (u+1) (by omega) inside eq.symm

private theorem cableShoulder_colors (x : EndOfLine.Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true) :
    scaledPathColor (x,⟨2,2⟩) = .north ∧ scaledPathColor (x,⟨2,3⟩) = .east ∧
      scaledPathColor (x,⟨2,4⟩) = .negative := by
  have side := wideSide x
  have two : 2 < planarSide x := by omega
  have three : 3 < planarSide x := by omega
  have ports : colorPorts x ⟨0,0⟩ = (some .east,some .east) := Prod.ext rfl (sourceColor_leaves x valid inverse)
  rw [scaledPathColor_chart x ⟨2,2⟩ (show (2 : Nat) ≤ 2 from le_rfl) (show (2 : Nat) ≤ 2 from le_rfl) two two,
    scaledPathColor_chart x ⟨2,3⟩ (show (2 : Nat) ≤ 2 from le_rfl) (show (2 : Nat) ≤ 3 by decide) two three,
    scaledPathColor_chart x ⟨2,4⟩ (show (2 : Nat) ≤ 2 from le_rfl) (show (2 : Nat) ≤ 4 by decide) two side]
  change stencilColor (colorPorts x ⟨0,0⟩,-1,-1) = .north ∧
    stencilColor (colorPorts x ⟨0,0⟩,-1,0) = .east ∧ stencilColor (colorPorts x ⟨0,0⟩,-1,1) = .negative
  rw [ports]
  decide

theorem squareColors_cable_shoulder (x : EndOfLine.Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true)
    (y : Nat) (low : 2 ≤ y) (high : y+1 ≤ planarSide x) : ¬ touchesAllColors (squareColors x ⟨1,y⟩) := by
  have side := wideSide x
  by_cases near : y = 2 ∨ y = 3
  · obtain ⟨a,b,c⟩ := cableShoulder_colors x valid inverse
    rcases near with rfl | rfl
    · simp [squareColors,cableColumn x 2 (by omega),cableColumn x 3 (by omega),a,b,touchesAllColors]
    · simp [squareColors,cableColumn x 3 (by omega),cableColumn x 4 (by omega),b,c,touchesAllColors]
  · intro triple
    have atCable (k : Nat) (bounds : y ≤ k ∧ k ≤ y+1) : scaledPathColor (x,⟨1,k⟩) ≠ .east := by
      rw [cableColumn_upper x k (by omega)]
      decide
    have east := triple.1
    simp only [squareColors,List.mem_cons,List.not_mem_nil,or_false] at east
    rcases east with eq | eq | eq | eq
    · exact atCable y (by omega) eq.symm
    · have eqY := colTwo_east_at_cable x y low (by omega) eq.symm
      omega
    · exact atCable (y+1) (by omega) eq.symm
    · have eqY := colTwo_east_at_cable x (y+1) (by omega) high eq.symm
      omega

end TFNP.PlanarPath
