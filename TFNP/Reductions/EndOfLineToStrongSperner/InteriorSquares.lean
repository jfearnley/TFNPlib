import TFNP.Reductions.EndOfLineToStrongSperner.ColorCharts

/-! # A square in the interior either lies at an endpoint or traverses one seam -/

namespace TFNP.PlanarPath

def squareCorners (p : GridPoint) : List GridPoint := [p,⟨p.x+1,p.y⟩,⟨p.x,p.y+1⟩,⟨p.x+1,p.y+1⟩]

theorem interior_square_endpoint (x : EndOfLine.Instance) (valid : x.valid = true) (p : GridPoint)
    (xLow : 2 ≤ p.x) (yLow : 2 ≤ p.y) (xHigh : p.x+1 < planarSide x) (yHigh : p.y+1 < planarSide x)
    (colors : touchesAllColors (squareColors x p)) :
    ∃ c ∈ squareCorners p, (colorPorts x (colorVertex c)).1.isSome ≠ (colorPorts x (colorVertex c)).2.isSome := by
  let u := colorAddress p.x
  let v := colorAddress p.y
  let a := colorOffset p.x
  let b := colorOffset p.y
  let original := colorPorts x ⟨u,v⟩
  have shaded (s t : Nat) (xMin : 2 ≤ s) (yMin : 2 ≤ t) (xMax : s < planarSide x) (yMax : t < planarSide x) :=
    scaledPathColor_chart x ⟨s,t⟩ xMin yMin xMax yMax
  have hl := shaded p.x p.y xLow yLow (by omega) (by omega)
  have hr := shaded (p.x+1) p.y (by omega) yLow xHigh (by omega)
  have tl := shaded p.x (p.y+1) xLow (by omega) (by omega) yHigh
  have tr := shaded (p.x+1) (p.y+1) (by omega) (by omega) xHigh yHigh
  unfold squareColors at colors
  change scaledPathColor (x,p) = _ at hl
  rw [hl,hr,tl,tr] at colors
  change touchesAllColors
    [stencilColor (original,a,b),
     stencilColor (colorPorts x ⟨colorAddress (p.x+1),v⟩,colorOffset (p.x+1),b),
     stencilColor (colorPorts x ⟨u,colorAddress (p.y+1)⟩,a,colorOffset (p.y+1)),
     stencilColor (colorPorts x ⟨colorAddress (p.x+1),colorAddress (p.y+1)⟩,colorOffset (p.x+1),colorOffset (p.y+1))] at colors
  rcases colorCoord_step p.x xLow with ⟨col,aLow,aHigh,nextA⟩ | ⟨col,atA,nextA⟩ <;>
    rcases colorCoord_step p.y yLow with ⟨row,bLow,bHigh,nextB⟩ | ⟨row,atB,nextB⟩
  · change colorAddress (p.x+1) = u at col
    change colorAddress (p.y+1) = v at row
    change colorOffset (p.x+1) = a+1 at nextA
    change colorOffset (p.y+1) = b+1 at nextB
    rw [col,row,nextA,nextB] at colors
    exact ⟨p,List.mem_cons_self ..,stencilSquare_imbalance original.1 original.2 a b ⟨aLow,aHigh⟩ ⟨bLow,bHigh⟩
      (colorPorts_turn x ⟨u,v⟩) colors⟩
  · change colorAddress (p.x+1) = u at col
    change colorAddress (p.y+1) = v+1 at row
    change colorOffset (p.x+1) = a+1 at nextA
    change b = 1 at atB
    rw [col,row,nextA,atB,nextB] at colors
    let second := colorPorts x ⟨u,v+1⟩
    have safe := stencilSeam_no_triple .north original second (-a) (-(a+1)) (by omega) (by omega)
      (colorPorts_forward x valid ⟨u,v⟩ ⟨u,v+1⟩ .north rfl)
      (colorPorts_backward x valid ⟨u,v⟩ ⟨u,v+1⟩ .north rfl) (colorPorts_turn x ⟨u,v⟩) (colorPorts_turn x ⟨u,v+1⟩)
    have verticalOrder := (touchesAllColors_perm (List.Perm.cons _ (.swap _ _ [_]))).mp colors
    exact (safe (by simpa [stencilSeam,Travel.dx,Travel.dy] using verticalOrder)).elim
  · change colorAddress (p.x+1) = u+1 at col
    change colorAddress (p.y+1) = v at row
    change a = 1 at atA
    change colorOffset (p.y+1) = b+1 at nextB
    rw [col,row,atA,nextA,nextB] at colors
    let second := colorPorts x ⟨u+1,v⟩
    have safe := stencilSeam_no_triple .east original second b (b+1) (by omega) (by omega)
      (colorPorts_forward x valid ⟨u,v⟩ ⟨u+1,v⟩ .east rfl)
      (colorPorts_backward x valid ⟨u,v⟩ ⟨u+1,v⟩ .east rfl) (colorPorts_turn x ⟨u,v⟩) (colorPorts_turn x ⟨u+1,v⟩)
    exact (safe (by simpa [stencilSeam,Travel.dx,Travel.dy] using colors)).elim
  · change a = 1 at atA
    change b = 1 at atB
    rw [atA,atB,nextA,nextB] at colors
    have glows := colors.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at glows
    rcases glows with east | east | east | east <;>
      exact (stencil_corner_avoids_east _ _ _ (by decide) (by decide) east.symm).elim

end TFNP.PlanarPath
