import TFNP.Reductions.EndOfLineToStrongSperner.BrouwerInterpolation

/-! # Recover all three colors from a refined sign-covering square -/

namespace TFNP.PlanarPath

def interpolateSquare (m : Nat) (color : GridPoint → BrouwerColor) (base p : GridPoint) : ColorWeights :=
  interpolate m ((p.x : Int) - (m : Int) * (base.x : Int))
    ((p.y : Int) - (m : Int) * (base.y : Int))
    (color base) (color ⟨base.x+1,base.y⟩) (color ⟨base.x,base.y+1⟩) (color ⟨base.x+1,base.y+1⟩)

def interpolateAt (m : Nat) (color : GridPoint → BrouwerColor) (p : GridPoint) : ColorWeights :=
  interpolateSquare m color ⟨p.x/m,p.y/m⟩ p

def inRefinementBox (m : Nat) (base p : GridPoint) : Prop :=
  m*base.x ≤ p.x ∧ p.x ≤ m*(base.x+1) ∧ m*base.y ≤ p.y ∧ p.y ≤ m*(base.y+1)

private theorem quotient_or_succ {m x y : Nat} (pos : 0 < m) (lo : m*x ≤ y) (hi : y ≤ m*(x+1)) :
    y/m = x ∨ (y = m*(x+1) ∧ y/m = x+1) := by
  by_cases equal : y = m*(x+1)
  · subst y
    exact Or.inr ⟨rfl,Nat.mul_div_cancel_left _ pos⟩
  · have strict : y < m*(x+1) := lt_of_le_of_ne hi equal
    have lower : x ≤ y/m := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using lo)
    have upper : y/m < x+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.mul_comm] using strict)
    exact Or.inl (by omega)

private theorem interpolate_right_edge (m v : Int) (a b c d a' c' : BrouwerColor) :
    interpolate m m v a b c d = interpolate m 0 v b a' d c' := by
  cases a <;> cases a' <;> cases c <;> cases c' <;>
    simp [interpolate,ColorWeights.add,weightTarget]

private theorem interpolate_top_edge (m u : Int) (a b c d a' b' : BrouwerColor) :
    interpolate m u m a b c d = interpolate m u 0 c d a' b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp [interpolate,ColorWeights.add,weightTarget]

theorem interpolateAt_eq_square (m : Nat) (positive : 0 < m) (color : GridPoint → BrouwerColor)
    (base p : GridPoint) (within : inRefinementBox m base p) :
    interpolateAt m color p = interpolateSquare m color base p := by
  rcases base with ⟨x,y⟩
  have xCases := quotient_or_succ positive within.1 within.2.1
  have yCases := quotient_or_succ positive within.2.2.1 within.2.2.2
  unfold interpolateAt
  rcases xCases with hx | ⟨atRight,hx⟩ <;> rcases yCases with hy | ⟨atTop,hy⟩
  · rw [hx,hy]
  · rw [hx,hy]
    have e : (p.y : Int) = (m : Int) * (y+1) := by exact_mod_cast atTop
    simp only [interpolateSquare,e,Int.natCast_add,Nat.cast_one]
    rw [show (m : Int)*(y+1) - m*(y+1) = 0 by ring,show (m : Int)*(y+1) - m*y = m by ring]
    exact (interpolate_top_edge ..).symm
  · rw [hx,hy]
    have e : (p.x : Int) = (m : Int) * (x+1) := by exact_mod_cast atRight
    simp only [interpolateSquare,e,Int.natCast_add,Nat.cast_one]
    rw [show (m : Int)*(x+1) - m*(x+1) = 0 by ring,show (m : Int)*(x+1) - m*x = m by ring]
    exact (interpolate_right_edge ..).symm
  · rw [hx,hy]
    have ex : (p.x : Int) = (m : Int) * (x+1) := by exact_mod_cast atRight
    have ey : (p.y : Int) = (m : Int) * (y+1) := by exact_mod_cast atTop
    simp only [interpolateSquare,ex,ey,Int.natCast_add,Nat.cast_one]
    rw [show (m : Int)*(x+1)-m*(x+1) = 0 by ring,show (m : Int)*(x+1)-m*x = m by ring,
      show (m : Int)*(y+1)-m*(y+1) = 0 by ring,show (m : Int)*(y+1)-m*y = m by ring]
    exact (interpolate_right_edge m 0 (color ⟨x,y+1⟩) (color ⟨x+1,y+1⟩)
      (color ⟨x,y+1+1⟩) (color ⟨x+1,y+1+1⟩) (color ⟨x+1+1,y+1⟩) (color ⟨x+1+1,y+1+1⟩)).symm.trans
      (interpolate_top_edge m m (color ⟨x,y⟩) (color ⟨x+1,y⟩) (color ⟨x,y+1⟩)
        (color ⟨x+1,y+1⟩) (color ⟨x,y+1+1⟩) (color ⟨x+1,y+1+1⟩)).symm

def refinementClose (p q : GridPoint) : Prop :=
  |(p.x : Int)-q.x| ≤ 1 ∧ |(p.y : Int)-q.y| ≤ 1

theorem interpolation_local (m : Nat) (positive : 0 < m) (color : GridPoint → BrouwerColor)
    (base p q : GridPoint) (pBox : inRefinementBox m base p) (qBox : inRefinementBox m base q)
    (close : refinementClose p q) (axis : Bool) :
    |(interpolateAt m color q).component axis - (interpolateAt m color p).component axis| ≤ 4*m := by
  rw [interpolateAt_eq_square m positive color base p pBox,interpolateAt_eq_square m positive color base q qBox]
  unfold interpolateSquare
  apply interpolate_close
  · simpa only [sub_sub_sub_cancel_right,abs_sub_comm] using close.1
  · simpa only [sub_sub_sub_cancel_right,abs_sub_comm] using close.2
  · rw [sub_nonneg]
    exact_mod_cast pBox.2.2.1
  · have b : (p.y : Int) ≤ (m : Int)*(base.y+1) := by exact_mod_cast pBox.2.2.2
    rw [mul_add,mul_one] at b
    omega
  · rw [sub_nonneg]
    exact_mod_cast qBox.1
  · have b : (q.x : Int) ≤ (m : Int)*(base.x+1) := by exact_mod_cast qBox.2.1
    rw [mul_add,mul_one] at b
    omega

theorem allColors_of_signCover (color : GridPoint → BrouwerColor) (base : GridPoint) (points : List GridPoint)
    (box : ∀ p ∈ points, inRefinementBox 16 base p)
    (close : ∀ p ∈ points, ∀ q ∈ points, refinementClose p q)
    (covers : ∀ axis : Bool,
      (∃ p ∈ points, 0 ≤ (interpolateAt 16 color p).component axis) ∧
      (∃ q ∈ points, (interpolateAt 16 color q).component axis ≤ 0)) :
    ∀ c : BrouwerColor, c ∈ [color base,color ⟨base.x+1,base.y⟩,color ⟨base.x,base.y+1⟩,
      color ⟨base.x+1,base.y+1⟩] := by
  obtain ⟨⟨p,mem,_⟩,_⟩ := covers false
  have bounded (axis : Bool) : |(interpolateSquare 16 color base p).component axis| ≤ 64 := by
    obtain ⟨⟨above,aboveMem,ha⟩,⟨below,belowMem,hb⟩⟩ := covers axis
    have nearAbove := interpolation_local 16 (by decide) color base p above (box p mem) (box above aboveMem)
      (close p mem above aboveMem) axis
    have nearBelow := interpolation_local 16 (by decide) color base p below (box p mem) (box below belowMem)
      (close p mem below belowMem) axis
    simp only [abs_le] at nearAbove nearBelow ⊢
    rw [← interpolateAt_eq_square 16 (by decide) color base p (box p mem)]
    constructor <;> omega
  exact allColors_of_small 16 _ _ 64 _ _ _ _ (by decide) (bounded false) (bounded true)

end TFNP.PlanarPath
