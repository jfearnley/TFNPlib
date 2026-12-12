import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SmoothedHeight

/-! # Uniform size and variation bounds for the smoothed gradient -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open scoped BigOperators

private theorem tensorSlope_change (r x y u v : Rat) (positive : 0 < r) (vSmall : |v| ≤ r) :
    |averagedTentSlope r (x+u)*averagedTent r (y+v) -
      averagedTentSlope r x*averagedTent r y| ≤
      (1/(2*r^2)+2)*(|u|+|v|) := by
  let ax := averagedTentSlope r (x+u)
  let a := averagedTentSlope r x
  let by' := averagedTent r (y+v)
  let b := averagedTent r y
  change |ax*by'-a*b| ≤ _
  rw [show ax*by'-a*b = (ax-a)*by'+a*(by'-b) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have aChange : |ax-a| ≤ |u|/r := by
    simpa only [ax,a,add_sub_cancel_left] using averagedTentSlope_lipschitz r (x+u) x positive
  have bChange : |by'-b| ≤ 2*|v| := averagedTent_change_abs_le r y v positive vSmall
  have left := mul_le_mul aChange (averagedTent_abs_le r (y+v) positive) (abs_nonneg _) (by positivity)
  have right := mul_le_mul (averagedTentSlope_abs_le r x positive) bChange (abs_nonneg _) zero_le_one
  have eq : |u|/r*(1/(2*r)) = (1/(2*r^2))*|u| := by ring
  rw [eq] at left
  nlinarith only [left,right,abs_nonneg u,mul_nonneg (by positivity : 0 ≤ 1/(2*r^2)) (abs_nonneg v)]

private theorem sum_abs_le_of_term {α : Type} (sites : Finset α) (term : α → Rat) (cap : Rat)
    (bounded : ∀ p ∈ sites, |term p| ≤ cap) :
    |∑ p ∈ sites, term p| ≤ (sites.card : Rat)*cap := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum bounded).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem smoothedGradient_lipschitz (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (cap r x y u v : Rat) (capNonneg : 0 ≤ cap) (positive : 0 < r)
    (bounded : ∀ p ∈ sites, |height p| ≤ cap) (uSmall : |u| ≤ r) (vSmall : |v| ≤ r) :
    let original := smoothedGradient sites height r x y
    let next := smoothedGradient sites height r (x+u) (y+v)
    let bound := (sites.card : Rat)*cap*(1/(2*r^2)+2)*(|u|+|v|)
    |next.1-original.1| ≤ bound ∧ |next.2-original.2| ≤ bound := by
  let k := (1/(2*r^2)+2)*(|u|+|v|)
  have localX (p : Int × Int) :
      |averagedTentSlope r (x+u-p.1)*averagedTent r (y+v-p.2) -
        averagedTentSlope r (x-p.1)*averagedTent r (y-p.2)| ≤ k := by
    simpa only [k, show x-(p.1 : Rat)+u = x+u-p.1 by ring, show y-(p.2 : Rat)+v = y+v-p.2 by ring]
      using tensorSlope_change r (x-p.1) (y-p.2) u v positive vSmall
  have localY (p : Int × Int) :
      |averagedTent r (x+u-p.1)*averagedTentSlope r (y+v-p.2) -
        averagedTent r (x-p.1)*averagedTentSlope r (y-p.2)| ≤ k := by
    simpa only [k, show x-(p.1 : Rat)+u = x+u-p.1 by ring, show y-(p.2 : Rat)+v = y+v-p.2 by ring,
      mul_comm (averagedTentSlope r (y+v-p.2)),mul_comm (averagedTentSlope r (y-p.2)),add_comm |v| |u|]
      using tensorSlope_change r (y-p.2) (x-p.1) v u positive uSmall
  have point (p : Int × Int) (member : p ∈ sites) (a b c d : Rat) (bound : |a*b-c*d| ≤ k) :
      |height p*a*b-height p*c*d| ≤ cap*k := by
    rw [show height p*a*b-height p*c*d = height p*(a*b-c*d) by ring,abs_mul]
    exact mul_le_mul (bounded p member) bound (abs_nonneg _) capNonneg
  have scale : (sites.card : Rat)*(cap*k) = (sites.card : Rat)*cap*(1/(2*r^2)+2)*(|u|+|v|) := by
    unfold k
    ring
  unfold smoothedGradient
  dsimp only
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← scale]
  exact ⟨sum_abs_le_of_term sites _ _ (fun p mem => point p mem _ _ _ _ (localX p)),
    sum_abs_le_of_term sites _ _ (fun p mem => point p mem _ _ _ _ (localY p))⟩

theorem smoothedGradient_abs_le (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (cap r x y : Rat) (capNonneg : 0 ≤ cap) (positive : 0 < r)
    (bounded : ∀ p ∈ sites, |height p| ≤ cap) :
    let g := smoothedGradient sites height r x y
    |g.1| ≤ (sites.card : Rat)*cap/(2*r) ∧ |g.2| ≤ (sites.card : Rat)*cap/(2*r) := by
  have bound (p : Int × Int) (member : p ∈ sites) (a b : Rat) (ha : |a| ≤ 1) (hb : |b| ≤ 1/(2*r)) :
      |height p*a*b| ≤ cap*(1/(2*r)) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_mul (bounded p member) ha (abs_nonneg _) capNonneg).trans_eq (mul_one _))
      hb (abs_nonneg _) capNonneg
  have scale : (sites.card : Rat)*cap/(2*r) = (sites.card : Rat)*(cap*(1/(2*r))) := by ring
  unfold smoothedGradient
  dsimp only
  rw [scale]
  constructor <;> apply sum_abs_le_of_term <;> intro p member
  · exact bound p member _ _ (averagedTentSlope_abs_le r _ positive) (averagedTent_abs_le r _ positive)
  · rw [mul_right_comm]
    exact bound p member _ _ (averagedTentSlope_abs_le r _ positive) (averagedTent_abs_le r _ positive)

end TFNP.QuadraticKKT.StaircaseSmoothing
