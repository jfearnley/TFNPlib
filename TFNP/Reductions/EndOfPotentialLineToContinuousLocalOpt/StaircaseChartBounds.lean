module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSegment

/-! # Uniform slope and curvature bounds on the finite staircase grid -/

namespace TFNP.MeteredSubdivision

public section

private theorem blend_abs_le (a b w maxValue : ℚ) (zero : 0 ≤ w) (one : w ≤ 1)
    (aBound : |a| ≤ maxValue) (bBound : |b| ≤ maxValue) : |blend a b w| ≤ maxValue := by
  unfold blend
  calc
    |(1-w)*a+w*b| ≤ |(1-w)*a|+|w*b| := abs_add_le ..
    _ ≤ (1-w)*maxValue+w*maxValue := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr one),abs_of_nonneg zero]
      exact add_le_add (mul_le_mul_of_nonneg_left aBound (sub_nonneg.mpr one)) (mul_le_mul_of_nonneg_left bBound zero)
    _ = maxValue := by ring

private theorem chart_height_bounds (s : CellHeights) (offset cap x y : ℚ)
    (bounded : ∀ a ∈ [s.bottomLeft,s.bottomRight,s.topLeft,s.topRight], 0 ≤ offset+a ∧ offset+a ≤ cap)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |s.mixed| ≤ 2*cap ∧ |s.slopeX y|+|s.slopeY x| ≤ 2*cap := by
  have edge (a b : ℚ)
      (ha : a ∈ [s.bottomLeft,s.bottomRight,s.topLeft,s.topRight])
      (hb : b ∈ [s.bottomLeft,s.bottomRight,s.topLeft,s.topRight]) :
      |a-b| ≤ cap := by
    obtain ⟨a0,a1⟩ := bounded a ha
    obtain ⟨b0,b1⟩ := bounded b hb
    exact abs_le.mpr ⟨by linarith only [a0,b1],by linarith only [a1,b0]⟩
  have lower := edge s.bottomRight s.bottomLeft (by simp) (by simp)
  have upper := edge s.topRight s.topLeft (by simp) (by simp)
  have left := edge s.topLeft s.bottomLeft (by simp) (by simp)
  have right := edge s.topRight s.bottomRight (by simp) (by simp)
  constructor
  · have form : s.mixed = (s.topRight-s.topLeft)-(s.bottomRight-s.bottomLeft) := by unfold CellHeights.mixed; ring
    rw [form]
    exact (abs_sub _ _).trans ((add_le_add upper lower).trans_eq (by ring))
  · exact (add_le_add (blend_abs_le _ _ _ _ y0 y1 lower upper)
      (blend_abs_le _ _ _ _ x0 x1 left right)).trans_eq (by ring)

def staircaseChartBound (side : Nat) : ℚ := 2*(4*(side : ℚ)+2)

theorem staircaseChartBounds (side : Nat) (path : ℤ × ℤ → Bool) (i j : ℤ) (x y : ℚ)
    (i0 : 0 ≤ i) (i1 : i+1 ≤ side) (j0 : 0 ≤ j) (j1 : j+1 ≤ side)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    let h := (ColorTemplate.at path i j).heights (2+2*((i : ℚ)+(j : ℚ)))
    |h.mixed| ≤ staircaseChartBound side ∧
      |h.slopeX y|+|h.slopeY x| ≤ staircaseChartBound side := by
  let c := ColorTemplate.at path i j
  let gap : ℚ := 2+2*((i : ℚ)+(j : ℚ))
  let h := c.heights gap
  let offset : ℚ := 2*(side : ℚ)-(i : ℚ)-(j : ℚ)
  have samples : (⟨c.bottomLeft.height side (i,j),c.bottomRight.height side (i+1,j),
      c.topLeft.height side (i,j+1),c.topRight.height side (i+1,j+1)⟩ : CellHeights) = h.shift offset :=
    c.sampleHeights side i j
  have bl : offset+h.bottomLeft = c.bottomLeft.height side (i,j) := (congrArg CellHeights.bottomLeft samples).symm
  have br : offset+h.bottomRight = c.bottomRight.height side (i+1,j) := (congrArg CellHeights.bottomRight samples).symm
  have tl : offset+h.topLeft = c.topLeft.height side (i,j+1) := (congrArg CellHeights.topLeft samples).symm
  have tr : offset+h.topRight = c.topRight.height side (i+1,j+1) := (congrArg CellHeights.topRight samples).symm
  apply chart_height_bounds h offset (4*(side : ℚ)+2) x y _ x0 x1 y0 y1
  intro z sample
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sample
  rcases sample with rfl | rfl | rfl | rfl
  · rw [bl]
    exact StaircaseColor.height_bound side (i,j) _ ⟨i0,by omega⟩ ⟨j0,by omega⟩
  · rw [br]
    exact StaircaseColor.height_bound side (i+1,j) _ ⟨by omega,i1⟩ ⟨j0,by omega⟩
  · rw [tl]
    exact StaircaseColor.height_bound side (i,j+1) _ ⟨i0,by omega⟩ ⟨by omega,j1⟩
  · rw [tr]
    exact StaircaseColor.height_bound side (i+1,j+1) _ ⟨by omega,i1⟩ ⟨by omega,j1⟩

end

end TFNP.MeteredSubdivision
