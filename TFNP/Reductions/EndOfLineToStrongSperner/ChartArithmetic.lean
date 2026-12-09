import TFNP.Reductions.EndOfLineToStrongSperner.SeparatedPlanarRoute

/-! # The integer coordinates of the crossing and coloring charts -/

namespace TFNP.PlanarPath

theorem gridChart_center_aligned (p : GridPoint) :
    (gridChart p).1.x%3 = 0 ∧ (gridChart p).1.y%3 = 0 := by
  change (3*((p.x+1)/3))%3 = 0 ∧ (3*((p.y+1)/3))%3 = 0
  omega

theorem gridChart_of_offsets (p center : GridPoint) (a b : Int)
    (alignedX : center.x%3 = 0) (alignedY : center.y%3 = 0)
    (rangeX : -1 ≤ a ∧ a ≤ 1) (rangeY : -1 ≤ b ∧ b ≤ 1)
    (atX : (p.x : Int) = (center.x : Int)+a) (atY : (p.y : Int) = (center.y : Int)+b) :
    gridChart p = (center,a,b) := by
  have x : 3*((p.x+1)/3) = center.x := by omega
  have y : 3*((p.y+1)/3) = center.y := by omega
  have px : (p.x : Int)-(center.x : Int) = a := by omega
  have py : (p.y : Int)-(center.y : Int) = b := by omega
  unfold gridChart
  rw [x,y]
  dsimp only
  rw [px,py]

theorem gridChart_coordinates (p : GridPoint) :
    ((gridChart p).1.x : Int)+(gridChart p).2.1 = p.x ∧
      ((gridChart p).1.y : Int)+(gridChart p).2.2 = p.y := by
  change (↑(3*((p.x+1)/3) : Nat) : Int) + ((p.x : Int)-↑(3*((p.x+1)/3) : Nat)) = p.x ∧
    (↑(3*((p.y+1)/3) : Nat) : Int) + ((p.y : Int)-↑(3*((p.y+1)/3) : Nat)) = p.y
  omega

theorem gridChart_center (p : GridPoint) (horizontal : p.x%3 = 0) (vertical : p.y%3 = 0) :
    gridChart p = (p,0,0) :=
  gridChart_of_offsets p p 0 0 horizontal vertical (by decide) (by decide) (by simp) (by simp)

theorem gridChart_east_seam (p : GridPoint) (hx : p.x%3 = 0) (hy : p.y%3 = 0) :
    gridChart ⟨p.x+1,p.y⟩ = (p,1,0) ∧ gridChart ⟨p.x+2,p.y⟩ = (⟨p.x+3,p.y⟩,-1,0) := by
  constructor
  · exact gridChart_of_offsets _ _ _ _ hx hy (by decide) (by decide) (by simp) (by simp)
  · exact gridChart_of_offsets _ _ _ _ (by change (p.x+3)%3 = 0; omega) hy (by decide) (by decide)
      (by change (↑(p.x+2) : Int) = (↑(p.x+3) : Int) - 1; omega) (by simp)

theorem gridChart_north_seam (p : GridPoint) (hx : p.x%3 = 0) (hy : p.y%3 = 0) :
    gridChart ⟨p.x,p.y+1⟩ = (p,0,1) ∧ gridChart ⟨p.x,p.y+2⟩ = (⟨p.x,p.y+3⟩,0,-1) := by
  constructor
  · exact gridChart_of_offsets _ _ _ _ hx hy (by decide) (by decide) (by simp) (by simp)
  · exact gridChart_of_offsets _ _ _ _ hx (by change (p.y+3)%3 = 0; omega) (by decide) (by decide)
      (by simp) (by change (↑(p.y+2) : Int) = (↑(p.y+3) : Int) - 1; omega)

end TFNP.PlanarPath
