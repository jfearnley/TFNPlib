import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleSamples
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleScaleBounds
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.InsetAscent

/-!
# Uniform estimates in the unit square

Rescaling the inset staircase to the unit square scales the
gradient by the side stretch, and the Taylor and gradient variation
constants by its square. A positive scale for the heights keeps the
smoothed values and all dyadic mesa samples within the required
ranges.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

noncomputable def MesaScale.variationBound (s : MesaScale) : Rat :=
  ((s.side : Rat)+1)^2*(4*(s.side : Rat)+2)*(1/(2*s.radius^2)+2)*s.span^2/(s.heightDen : Rat)

private theorem normalized_delta (s : MesaScale) (x y : Point) :
    (s.inset y).1 = (s.inset x).1+s.span*(y 0-x 0) ∧
      (s.inset y).2 = (s.inset x).2+s.span*(y 1-x 1) := by
  unfold MesaScale.inset
  constructor <;> simp only <;> ring

theorem normalizedHeight_taylor (s : MesaScale) (path : Int × Int → Bool)
    (sPos : 0 < s.radius) (hPos : 0 < s.heightDen) (x y : Point)
    (uSmall : |s.span*(y 0-x 0)| ≤ s.radius)
    (vSmall : |s.span*(y 1-x 1)| ≤ s.radius) :
    |s.height path y-s.height path x-dot (s.gradient path x) (fun i => y i-x i)| ≤
      s.variationBound*((y 0-x 0)^2+(y 1-x 1)^2) := by
  let sites := staircaseSites s.side ×ˢ staircaseSites s.side
  let raw := heightSample s.side path
  let p := s.inset x
  let q := s.inset y
  let g := smoothedGradient sites raw s.radius p.1 p.2
  have positive : (0 : Rat) < s.heightDen := by exact_mod_cast hPos
  have d := normalized_delta s x y
  let rem := smoothedHeight sites raw s.radius q.1 q.2 -
      smoothedHeight sites raw s.radius p.1 p.2 -
      (s.span*(y 0-x 0)*g.1+s.span*(y 1-x 1)*g.2)
  have eq : s.height path y-s.height path x-dot (s.gradient path x) (fun i => y i-x i) =
      rem/(s.heightDen : Rat) := by
    simp only [rem,MesaScale.height,MesaScale.gradient,dot,Fin.sum_univ_two,↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, p,q,g,sites,raw]
    ring
  have bound := smoothedHeight_taylor sites raw (4*(s.side : Rat)+2) s.radius p.1 p.2
    (s.span*(y 0-x 0)) (s.span*(y 1-x 1)) (by positivity) sPos
    (heightSample_abs_le s.side path) uSmall vSmall
  change |smoothedHeight sites raw s.radius (p.1+s.span*(y 0-x 0)) (p.2+s.span*(y 1-x 1)) -
    smoothedHeight sites raw s.radius p.1 p.2 - (s.span*(y 0-x 0)*g.1+s.span*(y 1-x 1)*g.2)| ≤ _ at bound
  rw [← d.1,← d.2] at bound
  rw [eq,abs_div,abs_of_pos positive]
  apply (div_le_div_of_nonneg_right bound positive.le).trans_eq
  simp only [MesaScale.variationBound,sites,Finset.card_product,staircaseSites_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem normalizedGradient_variation (s : MesaScale) (path : Int × Int → Bool)
    (sPos : 0 < s.radius) (hPos : 0 < s.heightDen) (stretch : 0 ≤ s.span) (x y : Point)
    (uSmall : |s.span*(y 0-x 0)| ≤ s.radius)
    (vSmall : |s.span*(y 1-x 1)| ≤ s.radius) :
    distanceLE (s.gradient path y) (s.gradient path x)
      (s.variationBound*(|y 0-x 0|+|y 1-x 1|)) := by
  let sites := staircaseSites s.side ×ˢ staircaseSites s.side
  let raw := heightSample s.side path
  let p := s.inset x
  let q := s.inset y
  let g := smoothedGradient sites raw s.radius p.1 p.2
  let g' := smoothedGradient sites raw s.radius q.1 q.2
  have positive : (0 : Rat) < s.heightDen := by exact_mod_cast hPos
  have d := normalized_delta s x y
  let err := (sites.card : Rat)*(4*(s.side : Rat)+2)*(1/(2*s.radius^2)+2)*
    (|s.span*(y 0-x 0)|+|s.span*(y 1-x 1)|)
  have bound := smoothedGradient_lipschitz sites raw (4*(s.side : Rat)+2) s.radius p.1 p.2
    (s.span*(y 0-x 0)) (s.span*(y 1-x 1)) (by positivity) sPos
    (heightSample_abs_le s.side path) uSmall vSmall
  change |(smoothedGradient sites raw s.radius (p.1+s.span*(y 0-x 0)) (p.2+s.span*(y 1-x 1))).1-g.1| ≤ err ∧
    |(smoothedGradient sites raw s.radius (p.1+s.span*(y 0-x 0)) (p.2+s.span*(y 1-x 1))).2-g.2| ≤ err at bound
  rw [← d.1,← d.2] at bound
  have component (a b : Rat) (le : |a-b| ≤ err) :
      |s.span/(s.heightDen : Rat)*a-s.span/(s.heightDen : Rat)*b| ≤
        s.variationBound*(|y 0-x 0|+|y 1-x 1|) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg stretch positive.le)]
    apply (mul_le_mul_of_nonneg_left le (div_nonneg stretch positive.le)).trans_eq
    simp only [err,MesaScale.variationBound,abs_mul,abs_of_nonneg stretch,sites,
      Finset.card_product,staircaseSites_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  intro axis
  by_cases zero : axis = 0
  · change |s.span/(s.heightDen : Rat)*(if axis = 0 then g'.1 else g'.2)-
      s.span/(s.heightDen : Rat)*(if axis = 0 then g.1 else g.2)| ≤ _
    rw [ite_eq_left zero,ite_eq_left zero]
    exact component _ _ bound.1
  · change |s.span/(s.heightDen : Rat)*(if axis = 0 then g'.1 else g'.2)-
      s.span/(s.heightDen : Rat)*(if axis = 0 then g.1 else g.2)| ≤ _
    rw [ite_eq_right zero,ite_eq_right zero]
    exact component _ _ bound.2

end TFNP.QuadraticKKT.StaircaseSmoothing
