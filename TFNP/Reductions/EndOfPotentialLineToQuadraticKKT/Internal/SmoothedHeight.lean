import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.TensorSmoothing

/-!
# A smoothed height field on a finite staircase grid

The tensor weights and their two derivatives are summed against the
lattice heights. The Taylor and gradient estimates can be expressed
using the size and height bound of the grid. The circuit will use
the local support of the weights to evaluate these sums.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open scoped BigOperators

noncomputable def smoothedHeight (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (radius x y : Rat) : Rat :=
  ∑ p ∈ sites, height p*averagedTent radius (x-p.1)*averagedTent radius (y-p.2)

noncomputable def smoothedGradient (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (radius x y : Rat) : Rat × Rat :=
  (∑ p ∈ sites, height p*averagedTentSlope radius (x-p.1)*averagedTent radius (y-p.2),
   ∑ p ∈ sites, height p*averagedTent radius (x-p.1)*averagedTentSlope radius (y-p.2))

theorem smoothedHeight_taylor (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (cap radius x y u v : Rat) (capNonneg : 0 ≤ cap) (radiusPos : 0 < radius)
    (bounded : ∀ p ∈ sites, |height p| ≤ cap) (uSmall : |u| ≤ radius) (vSmall : |v| ≤ radius) :
    let g := smoothedGradient sites height radius x y
    |smoothedHeight sites height radius (x+u) (y+v) - smoothedHeight sites height radius x y -
      (u*g.1+v*g.2)| ≤ (sites.card : Rat)*cap*(1/(2*radius^2)+2)*(u^2+v^2) := by
  let a := fun p : Int × Int => averagedTent radius (x-p.1)
  let b := fun p : Int × Int => averagedTent radius (y-p.2)
  let nextA := fun p : Int × Int => averagedTent radius (x+u-p.1)
  let nextB := fun p : Int × Int => averagedTent radius (y+v-p.2)
  let da := fun p : Int × Int => averagedTentSlope radius (x-p.1)
  let db := fun p : Int × Int => averagedTentSlope radius (y-p.2)
  let err := fun p : Int × Int => nextA p*nextB p-a p*b p-(u*da p*b p+v*a p*db p)
  have expansion :
      smoothedHeight sites height radius (x+u) (y+v) - smoothedHeight sites height radius x y -
        (u*(smoothedGradient sites height radius x y).1+v*(smoothedGradient sites height radius x y).2) =
        ∑ p ∈ sites, height p*err p := by
    unfold smoothedHeight smoothedGradient
    dsimp only
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [err,a,b,nextA,nextB,da,db]
    ring
  have errBound (p : Int × Int) : |err p| ≤ (1/(2*radius^2)+2)*(u^2+v^2) := by
    have h := averagedTent_tensor_remainder radius (x-p.1) (y-p.2) u v radiusPos uSmall vSmall
    simpa only [err,a,b,nextA,nextB,da,db,
      show x-(p.1 : Rat)+u = x+u-p.1 by ring,show y-(p.2 : Rat)+v = y+v-p.2 by ring] using h
  dsimp only
  rw [expansion]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    (∑ p ∈ sites, |height p*err p|) ≤ ∑ _p ∈ sites, cap*((1/(2*radius^2)+2)*(u^2+v^2)) := by
      apply Finset.sum_le_sum
      intro p member
      rw [abs_mul]
      exact mul_le_mul (bounded p member) (errBound p) (abs_nonneg _) capNonneg
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end TFNP.QuadraticKKT.StaircaseSmoothing
