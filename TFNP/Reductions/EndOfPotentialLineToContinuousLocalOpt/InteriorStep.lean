module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.InteriorTemplateClassifier

/-! # Exact improvement of the interpolated staircase potential within a cell -/

namespace TFNP.MeteredSubdivision

@[expose] public section

def staircaseHeight (side : Nat) (path : ℤ × ℤ → Bool) (x y : ℚ) : ℚ :=
  cartesianGrid (fun i j => (staircaseColor path (i,j)).height side (i,j)) x y

def staircaseVelocity (path : ℤ × ℤ → Bool) (x y : ℚ) : ℚ × ℚ :=
  (cartesianGrid (fun i j => (staircaseColor path (i,j)).displacement.1) x y,
   cartesianGrid (fun i j => (staircaseColor path (i,j)).displacement.2) x y)

theorem staircaseVelocity_bound (path : ℤ × ℤ → Bool) (x y : ℚ) :
    |(staircaseVelocity path x y).1| ≤ 1 ∧ |(staircaseVelocity path x y).2| ≤ 1 := by
  exact ⟨cartesianGrid_bounded _ 1 (fun i j => (StaircaseColor.displacement_bound _).1) x y,
    cartesianGrid_bounded _ 1 (fun i j => (StaircaseColor.displacement_bound _).2) x y⟩

theorem staircaseVelocity_on (path : ℤ × ℤ → Bool) (i j : ℤ) (x y : ℚ)
    (xlo : 0 ≤ x) (xhi : x ≤ 1) (ylo : 0 ≤ y) (yhi : y ≤ 1) :
    staircaseVelocity path ((i : ℚ)+x) ((j : ℚ)+y) =
      ((ColorTemplate.at path i j).horizontal.interpolate x y,(ColorTemplate.at path i j).vertical.interpolate x y) := by
  unfold staircaseVelocity
  rw [cartesianGrid_on _ i j x y xlo xhi ylo yhi,cartesianGrid_on _ i j x y xlo xhi ylo yhi]
  rfl

theorem staircaseHeight_on (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ) (x y : ℚ)
    (xlo : 0 ≤ x) (xhi : x ≤ 1) (ylo : 0 ≤ y) (yhi : y ≤ 1) :
    staircaseHeight side path ((i : ℚ)+x) ((j : ℚ)+y) =
      2*(side : ℚ)-(i : ℚ)-(j : ℚ)+((ColorTemplate.at path i j).heights (2+2*((i : ℚ)+(j : ℚ)))).interpolate x y := by
  unfold staircaseHeight
  rw [cartesianGrid_on _ i j x y xlo xhi ylo yhi]
  let c := ColorTemplate.at path i j
  change (⟨c.bottomLeft.height side (i,j),c.bottomRight.height side (i+1,j),
    c.topLeft.height side (i,j+1),c.topRight.height side (i+1,j+1)⟩ : CellHeights).interpolate x y = _
  rw [c.sampleHeights,CellHeights.interpolate_shift]

theorem staircaseStep_interior (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ) (x y δ curvature : ℚ)
    (starts : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) (step : 0 ≤ δ)
    (level : 0 ≤ i+j) (interior : ColorTemplate.at path i j ∈ interiorTemplates)
    (mixed : |((ColorTemplate.at path i j).heights (2+2*((i : ℚ)+(j : ℚ)))).mixed| ≤ curvature)
    (stays : let d := staircaseVelocity path ((i : ℚ)+x) ((j : ℚ)+y)
      0 ≤ x+δ*d.1 ∧ x+δ*d.1 ≤ 1 ∧ 0 ≤ y+δ*d.2 ∧ y+δ*d.2 ≤ 1) :
    let d := staircaseVelocity path ((i : ℚ)+x) ((j : ℚ)+y)
    δ-δ^2*curvature ≤ staircaseHeight side path ((i : ℚ)+(x+δ*d.1)) ((j : ℚ)+(y+δ*d.2)) -
      staircaseHeight side path ((i : ℚ)+x) ((j : ℚ)+y) := by
  let d := staircaseVelocity path ((i : ℚ)+x) ((j : ℚ)+y)
  let c := ColorTemplate.at path i j
  let gap : ℚ := 2+2*((i : ℚ)+(j : ℚ))
  have levelRat : 0 ≤ (i : ℚ)+(j : ℚ) := by exact_mod_cast level
  have jump : 2 ≤ gap := by dsimp only [gap]; linarith
  have rises := c.interior_gain interior gap x y jump starts.1 starts.2.1 starts.2.2.1 starts.2.2.2
  have dEq : d = (c.horizontal.interpolate x y,c.vertical.interpolate x y) :=
    staircaseVelocity_on path i j x y starts.1 starts.2.1 starts.2.2.1 starts.2.2.2
  have gain : 1 ≤ (c.heights gap).slopeX y*d.1+(c.heights gap).slopeY x*d.2 := by rw [dEq]; exact rises
  have speed : |d.1| ≤ 1 ∧ |d.2| ≤ 1 := staircaseVelocity_bound path _ _
  have improvement := (c.heights gap).step_gain x y d.1 d.2 δ 1 curvature step speed.1 speed.2 mixed gain
  change δ-δ^2*curvature ≤ staircaseHeight side path ((i : ℚ)+(x+δ*d.1)) ((j : ℚ)+(y+δ*d.2)) -
    staircaseHeight side path ((i : ℚ)+x) ((j : ℚ)+y)
  rw [staircaseHeight_on side path i j _ _ stays.1 stays.2.1 stays.2.2.1 stays.2.2.2,
    staircaseHeight_on side path i j x y starts.1 starts.2.1 starts.2.2.1 starts.2.2.2]
  simpa only [mul_one,add_sub_add_left_eq_sub] using improvement

end

end TFNP.MeteredSubdivision
