module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseStencil
public import Mathlib.Data.Fin.VecNotation

/-!
# Directional improvement in the interior templates

The directional derivative is a polynomial of degree at most two in each
coordinate. Its Bernstein coefficients certify positivity over the entire
unit cell. The proof checks both the coefficients at the smallest height
jump and their change per unit increase of that jump.
-/

namespace TFNP.MeteredSubdivision

@[expose] public section

structure ColorTemplate where
  bottomLeft : StaircaseColor
  bottomRight : StaircaseColor
  topLeft : StaircaseColor
  topRight : StaircaseColor
  deriving DecidableEq, Repr

end

public section

open StaircaseColor in
@[expose] def interiorTemplates : List ColorTemplate :=
  [⟨east,east,south,east⟩,⟨east,east,south,south⟩,⟨east,north,east,east⟩,⟨east,north,east,north⟩,
   ⟨southwest,southwest,southwest,southwest⟩,⟨southwest,southwest,west,southwest⟩,
   ⟨southwest,southwest,west,west⟩,⟨southwest,south,southwest,southwest⟩,⟨southwest,south,southwest,south⟩,
   ⟨north,north,east,east⟩,⟨north,north,east,north⟩,⟨north,west,north,north⟩,⟨north,west,north,west⟩,
   ⟨south,east,south,east⟩,⟨south,east,south,south⟩,⟨south,south,southwest,southwest⟩,
   ⟨south,south,southwest,south⟩,⟨west,southwest,west,southwest⟩,⟨west,southwest,west,west⟩,
   ⟨west,west,north,north⟩,⟨west,west,north,west⟩]

private def highColor : StaircaseColor → Bool
  | .east | .north => true
  | _ => false

private def relativeHeight (gap offset : ℚ) (color : StaircaseColor) : ℚ :=
  (if highColor color then 1 else 0)*gap + (if highColor color then offset else -offset)

def ColorTemplate.heights (c : ColorTemplate) (gap : ℚ) : CellHeights :=
  ⟨relativeHeight gap 0 c.bottomLeft,relativeHeight gap 1 c.bottomRight,
    relativeHeight gap 1 c.topLeft,relativeHeight gap 2 c.topRight⟩

@[expose] def ColorTemplate.horizontal (c : ColorTemplate) : CellHeights :=
  ⟨c.bottomLeft.displacement.1,c.bottomRight.displacement.1,c.topLeft.displacement.1,c.topRight.displacement.1⟩

@[expose] def ColorTemplate.vertical (c : ColorTemplate) : CellHeights :=
  ⟨c.bottomLeft.displacement.2,c.bottomRight.displacement.2,c.topLeft.displacement.2,c.topRight.displacement.2⟩

@[expose] def ColorTemplate.gain (c : ColorTemplate) (gap x y : ℚ) : ℚ :=
  (c.heights gap).slopeX y * c.horizontal.interpolate x y +
    (c.heights gap).slopeY x * c.vertical.interpolate x y

theorem ColorTemplate.sampleHeights (c : ColorTemplate) (side : Nat) (i j : ℤ) :
    (⟨c.bottomLeft.height side (i,j),c.bottomRight.height side (i+1,j),
      c.topLeft.height side (i,j+1),c.topRight.height side (i+1,j+1)⟩ : CellHeights) =
      (c.heights (2+2*((i : ℚ)+(j : ℚ)))).shift (2*(side : ℚ)-(i : ℚ)-(j : ℚ)) := by
  have value (color : StaircaseColor) (dx dy : ℤ) :
      color.height side (i+dx,j+dy) = 2*(side : ℚ)-(i : ℚ)-(j : ℚ) +
        relativeHeight (2+2*((i : ℚ)+(j : ℚ))) ((dx : ℚ)+(dy : ℚ)) color := by
    cases color <;> simp only [StaircaseColor.height,relativeHeight,highColor,Bool.false_eq_true,↓reduceIte,
      Int.cast_add,zero_mul,one_mul,zero_add] <;> ring
  unfold ColorTemplate.heights CellHeights.shift
  congr 1
  · simpa only [add_zero,Int.cast_zero] using value c.bottomLeft 0 0
  · simpa only [add_zero,Int.cast_zero,Int.cast_one] using value c.bottomRight 1 0
  · simpa only [add_zero,zero_add,Int.cast_zero,Int.cast_one] using value c.topLeft 0 1
  · simpa only [Int.cast_one,one_add_one_eq_two] using value c.topRight 1 1

private def coefficients (f : ℚ → ℚ) : Fin 3 → ℚ :=
  ![f 0,2*f (1/2)-(f 0+f 1)/2,f 1]

private def polynomial (values : Fin 3 → ℚ) (x : ℚ) : ℚ :=
  values 0*(1-x)^2+2*values 1*x*(1-x)+values 2*x^2

private def coefficients₂ (f : ℚ → ℚ → ℚ) (i j : Fin 3) : ℚ :=
  coefficients (fun y => coefficients (fun x => f x y) i) j

private def polynomial₂ (p : Fin 3 → Fin 3 → ℚ) (x y : ℚ) : ℚ :=
  polynomial (fun i => polynomial (p i) y) x

private def baseCoefficients (c : ColorTemplate) : Fin 3 → Fin 3 → ℚ :=
  coefficients₂ (fun x y => c.gain 2 x y-1)

private def changeCoefficients (c : ColorTemplate) : Fin 3 → Fin 3 → ℚ :=
  coefficients₂ (fun x y => c.gain 3 x y-c.gain 2 x y)

private theorem base_reconstruct (c : ColorTemplate) (x y : ℚ) :
    polynomial₂ (baseCoefficients c) x y = c.gain 2 x y-1 := by
  simp [polynomial₂,polynomial,baseCoefficients,coefficients₂,coefficients,ColorTemplate.gain,
    CellHeights.interpolate,CellHeights.slopeX,CellHeights.slopeY,blend]
  ring

private theorem change_reconstruct (c : ColorTemplate) (x y : ℚ) :
    polynomial₂ (changeCoefficients c) x y = c.gain 3 x y-c.gain 2 x y := by
  simp [polynomial₂,polynomial,changeCoefficients,coefficients₂,coefficients,ColorTemplate.gain,
    CellHeights.interpolate,CellHeights.slopeX,CellHeights.slopeY,blend]
  ring

private theorem gain_affine (c : ColorTemplate) (amount x y : ℚ) :
    c.gain (2+amount) x y-1 = (c.gain 2 x y-1)+amount*(c.gain 3 x y-c.gain 2 x y) := by
  simp only [ColorTemplate.gain,ColorTemplate.heights,relativeHeight,CellHeights.slopeX,CellHeights.slopeY,blend]
  ring

private theorem polynomial_nonnegative (p : Fin 3 → ℚ) (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1)
    (coeff : ∀ i, 0 ≤ p i) : 0 ≤ polynomial p x := by
  unfold polynomial
  exact add_nonneg (add_nonneg (mul_nonneg (coeff 0) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coeff 1)) lo) (sub_nonneg.mpr hi)))
    (mul_nonneg (coeff 2) (sq_nonneg _))

private theorem polynomial₂_nonnegative (p : Fin 3 → Fin 3 → ℚ) (x y : ℚ)
    (loX : 0 ≤ x) (hiX : x ≤ 1) (loY : 0 ≤ y) (hiY : y ≤ 1) (coeff : ∀ i j, 0 ≤ p i j) :
    0 ≤ polynomial₂ p x y :=
  polynomial_nonnegative _ x loX hiX (fun i => polynomial_nonnegative _ y loY hiY (coeff i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem interior_coefficients :
    ∀ c ∈ interiorTemplates, ∀ i j : Fin 3, 0 ≤ baseCoefficients c i j ∧ 0 ≤ changeCoefficients c i j := by
  have certified : interiorTemplates.all (fun c => decide
      (∀ i j : Fin 3, 0 ≤ baseCoefficients c i j ∧ 0 ≤ changeCoefficients c i j)) = true := by decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp certified c hc)

theorem ColorTemplate.interior_gain (c : ColorTemplate) (valid : c ∈ interiorTemplates)
    (gap x y : ℚ) (minimum : 2 ≤ gap) (loX : 0 ≤ x) (hiX : x ≤ 1) (loY : 0 ≤ y) (hiY : y ≤ 1) :
    1 ≤ c.gain gap x y := by
  have base := polynomial₂_nonnegative (baseCoefficients c) x y loX hiX loY hiY
    (fun i j => (interior_coefficients c valid i j).1)
  have extra := polynomial₂_nonnegative (changeCoefficients c) x y loX hiX loY hiY
    (fun i j => (interior_coefficients c valid i j).2)
  rw [base_reconstruct] at base
  rw [change_reconstruct] at extra
  apply sub_nonneg.mp
  rw [show gap = 2+(gap-2) by ring,gain_affine]
  exact add_nonneg base (mul_nonneg (sub_nonneg.mpr minimum) extra)

end

end TFNP.MeteredSubdivision
