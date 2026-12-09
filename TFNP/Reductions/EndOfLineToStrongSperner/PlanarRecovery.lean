import TFNP.Reductions.EndOfLineToStrongSperner.BorderShoulders
import TFNP.Reductions.EndOfLineToStrongSperner.ColorBounds
import TFNP.Reductions.EndOfLineToStrongSperner.InteriorSquares

/-! # A trichromatic square recovers a vertex of the source EndOfLine instance -/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)

private theorem outerSquare_avoids_colors (x : EndOfLine.Instance) (p : GridPoint)
    (xLow : 1 ≤ p.x) (yLow : 2 ≤ p.y) (xHigh : p.x+1 ≤ planarSide x) (yHigh : p.y+1 ≤ planarSide x)
    (outer : p.x+1 = planarSide x ∨ p.y+1 = planarSide x) : ¬ touchesAllColors (squareColors x p) := by
  have side := wideSide x
  have shade (u v : Nat) (ux : p.x ≤ u ∧ u ≤ p.x+1) (vy : p.y ≤ v ∧ v ≤ p.y+1) :
      scaledPathColor (x,⟨u,v⟩) = .negative := by
    by_cases right : u = planarSide x
    · rw [right]
      exact scaledPathColor_right x v (by omega)
    · by_cases top : v = planarSide x
      · rw [top]
        exact scaledPathColor_top x u (by omega)
      · by_cases cable : u = 1
        · subst u
          have high : 3 < v := by omega
          exact cableColumn_upper x v high
        · have insideX : u < planarSide x := by omega
          have insideY : v < planarSide x := by omega
          have outside : u+1 = planarSide x ∨ v+1 = planarSide x := by omega
          have uLow : 2 ≤ u := by omega
          have vLow : 2 ≤ v := by omega
          exact scaledColor_outer_row x ⟨u,v⟩ uLow vLow insideX insideY outside
  have a := shade p.x p.y ⟨le_rfl,Nat.le_succ _⟩ ⟨le_rfl,Nat.le_succ _⟩
  have b := shade (p.x+1) p.y ⟨Nat.le_succ _,le_rfl⟩ ⟨le_rfl,Nat.le_succ _⟩
  have c := shade p.x (p.y+1) ⟨le_rfl,Nat.le_succ _⟩ ⟨Nat.le_succ _,le_rfl⟩
  have d := shade (p.x+1) (p.y+1) ⟨Nat.le_succ _,le_rfl⟩ ⟨Nat.le_succ _,le_rfl⟩
  change scaledPathColor (x,p) = .negative at a
  simp [squareColors,a,b,c,d,touchesAllColors]

theorem square_has_colorEndpoint (x : EndOfLine.Instance) (valid : x.valid = true) (inverse : inverseAt x x.zero = true)
    (p : GridPoint) (xHigh : p.x < planarSide x) (yHigh : p.y < planarSide x)
    (colors : touchesAllColors (squareColors x p)) :
    ∃ c ∈ squareCorners p, (colorPorts x (colorVertex c)).1.isSome ≠ (colorPorts x (colorVertex c)).2.isSome := by
  by_cases left : p.x = 0
  · have e : p = ⟨0,p.y⟩ := by cases p; cases left; rfl
    exact (squareColors_left x p.y (e ▸ colors)).elim
  · by_cases bottom : p.y = 0
    · have e : p = ⟨p.x,0⟩ := by cases p; cases bottom; rfl
      exact (squareColors_bottom x p.x (e ▸ colors)).elim
    · by_cases shoulder : p.y = 1
      · have e : p = ⟨p.x,1⟩ := by cases p; cases shoulder; rfl
        exact (squareColors_bottom_shoulder x p.x (by omega) xHigh (e ▸ colors)).elim
      · by_cases cable : p.x = 1
        · have e : p = ⟨1,p.y⟩ := by cases p; cases cable; rfl
          exact (squareColors_cable_shoulder x valid inverse p.y (by omega) yHigh (e ▸ colors)).elim
        · by_cases outer : p.x+1 = planarSide x ∨ p.y+1 = planarSide x
          · exact (outerSquare_avoids_colors x p (by omega) (by omega) xHigh yHigh outer colors).elim
          · exact interior_square_endpoint x valid p (by omega) (by omega) (by omega) (by omega) colors

def hasColorEndpoint (input : EndOfLine.Instance × GridPoint) : Bool :=
  let ports := colorPorts input.1 (colorVertex input.2)
  !(ports.1.isSome == ports.2.isSome)

def recoverCoarseLine (input : EndOfLine.Instance × GridPoint) : EndOfLine.Answer :=
  let (x,p) := input
  if !x.valid then .invalidInstance
  else if !inverseAt x x.zero then .vertex x.zero
  else
    match (squareCorners p).find? (fun c => hasColorEndpoint (x,c)) with
    | some c => .vertex (bitsAt x ((colorVertex c).y/6))
    | none => .vertex x.zero

theorem recoverCoarseLine_correct (x : EndOfLine.Instance) (p : GridPoint)
    (xHigh : p.x < planarSide x) (yHigh : p.y < planarSide x)
    (colors : touchesAllColors (squareColors x p)) : EndOfLine.IsSolution x (recoverCoarseLine (x,p)) := by
  cases valid : x.valid
  · simp [recoverCoarseLine,valid,EndOfLine.IsSolution,EndOfLine.check]
  · cases inverse : inverseAt x x.zero
    · simpa [recoverCoarseLine,valid,inverse] using EndOfLine.zero_of_failed_inverse x valid inverse
    · obtain ⟨c,member,endpoint⟩ := square_has_colorEndpoint x valid inverse p xHigh yHigh colors
      have seen : hasColorEndpoint (x,c) = true := by simpa [hasColorEndpoint] using endpoint
      cases chosen : (squareCorners p).find? (fun t => hasColorEndpoint (x,t)) with
      | none =>
        have wrong := List.find?_eq_none.mp chosen c member
        rw [seen] at wrong
        contradiction
      | some t =>
        have differs : (colorPorts x (colorVertex t)).1.isSome ≠ (colorPorts x (colorVertex t)).2.isSome := by
          simpa [hasColorEndpoint] using List.find?_some chosen
        have accepted := (colorEndpoint_recovers x valid inverse (colorVertex t) differs).2
        simpa [recoverCoarseLine,valid,inverse,chosen] using accepted

end TFNP.PlanarPath
