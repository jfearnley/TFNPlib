import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-!
# Transfer a triangular coloring to a square grid

Refine each grid spacing by three. Each unit square in the refined
grid maps to at most two distinct original points or to one of the
original triangulation's triangles.

## References

Chen and Deng, §6 and Figures 4–5 of
[On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/download/).
-/

namespace TFNP.PlanarPath

open PTime.Encoding

def subdivisionPoint (p : GridPoint) : GridPoint :=
  let x := p.x/3
  let y := p.y/3
  let i := p.x%3
  let j := p.y%3
  if j == 2 then ⟨x,y+1⟩
  else if i == 2 || (i == 1 && j == 1) then ⟨x+1,y⟩
  else ⟨x,y⟩

def cellCorners (p : GridPoint) : List GridPoint :=
  [p,⟨p.x+1,p.y⟩,⟨p.x,p.y+1⟩,⟨p.x+1,p.y+1⟩]

def lowerTriangle (x y : Nat) : List GridPoint := [⟨x,y⟩,⟨x+1,y⟩,⟨x,y+1⟩]
def upperTriangle (x y : Nat) : List GridPoint := [⟨x+1,y+1⟩,⟨x+1,y⟩,⟨x,y+1⟩]

private theorem local_case (x y i j : Nat) (iWidth : i < 3) (jWidth : j < 3) :
    let mapped := (cellCorners ⟨3*x+i,3*y+j⟩).map subdivisionPoint
    (∃ a b : GridPoint, ∀ point ∈ mapped, point = a ∨ point = b) ∨
      (i = 0 ∧ j = 1 ∧ ∀ point ∈ mapped, point ∈ lowerTriangle x y) ∨
      (i = 2 ∧ j = 1 ∧ ∀ point ∈ mapped, point ∈ upperTriangle x y) := by
  have remX : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have remY : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases remX with rfl | rfl | rfl <;> rcases remY with rfl | rfl | rfl
  all_goals
    simp only [cellCorners,List.map_cons,List.map_nil,subdivisionPoint]
  all_goals
    have x0 : (3*x)/3 = x := by omega
    have x1 : (3*x+1)/3 = x := by omega
    have x2 : (3*x+2)/3 = x := by omega
    have x3 : (3*x+2+1)/3 = x+1 := by omega
    have y0 : (3*y)/3 = y := by omega
    have y1 : (3*y+1)/3 = y := by omega
    have y2 : (3*y+2)/3 = y := by omega
    have y3 : (3*y+2+1)/3 = y+1 := by omega
    have mx0 : (3*x)%3 = 0 := by omega
    have mx1 : (3*x+1)%3 = 1 := by omega
    have mx2 : (3*x+2)%3 = 2 := by omega
    have mx3 : (3*x+2+1)%3 = 0 := by omega
    have my0 : (3*y)%3 = 0 := by omega
    have my1 : (3*y+1)%3 = 1 := by omega
    have my2 : (3*y+2)%3 = 2 := by omega
    have my3 : (3*y+2+1)%3 = 0 := by omega
  all_goals
    try simp only [Nat.add_zero] at *
    simp only [x0,x1,x2,x3,y0,y1,y2,y3,mx0,mx1,mx2,mx3,my0,my1,my2,my3,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,OfNat.ofNat,reduceCtorEq,↓reduceIte,
      List.mem_cons,List.mem_nil_iff,or_false]
  · left
    exact ⟨⟨x,y⟩,⟨x+1,y⟩,by aesop⟩
  · exact Or.inr (Or.inl ⟨True.intro,True.intro,by simp [lowerTriangle]⟩)
  · left
    exact ⟨⟨x,y+1⟩,⟨x+1,y+1⟩,by aesop⟩
  · left
    exact ⟨⟨x,y⟩,⟨x+1,y⟩,by aesop⟩
  · left
    exact ⟨⟨x+1,y⟩,⟨x,y+1⟩,by aesop⟩
  · left
    exact ⟨⟨x,y+1⟩,⟨x+1,y+1⟩,by aesop⟩
  · left
    exact ⟨⟨x,y⟩,⟨x+1,y⟩,by aesop⟩
  · exact Or.inr (Or.inr ⟨True.intro,True.intro,by simp [upperTriangle]⟩)
  · left
    exact ⟨⟨x,y+1⟩,⟨x+1,y+1⟩,by aesop⟩

theorem subdivisionCell (p : GridPoint) :
    let mapped := (cellCorners p).map subdivisionPoint
    (∃ a b : GridPoint, ∀ point ∈ mapped, point = a ∨ point = b) ∨
      (p.x%3 = 0 ∧ p.y%3 = 1 ∧ ∀ point ∈ mapped, point ∈ lowerTriangle (p.x/3) (p.y/3)) ∨
      (p.x%3 = 2 ∧ p.y%3 = 1 ∧ ∀ point ∈ mapped, point ∈ upperTriangle (p.x/3) (p.y/3)) := by
  have result := local_case (p.x/3) (p.y/3) (p.x%3) (p.y%3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  dsimp only at result
  rw [Nat.div_add_mod,Nat.div_add_mod] at result
  rcases p
  exact result

ptime_compile_compact subdivisionPoint

end TFNP.PlanarPath
