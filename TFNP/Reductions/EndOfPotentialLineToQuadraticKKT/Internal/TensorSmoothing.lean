import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.TentOnCell

/-!
# A rational first-order bound for the smoothed staircase

The smoothing kernel in two dimensions is a product of the two
one-dimensional kernels. The linear terms of the product give the
two gradient coordinates. The remainder is bounded quadratically in
the coordinate displacements.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

private theorem tentPrimitive_in_unit (x : Rat) : 0 ≤ tentPrimitive x ∧ tentPrimitive x ≤ 1 := by
  by_cases below : x ≤ -1
  · rw [tentPrimitive_of_le_neg_one x below]
    norm_num
  by_cases above : 1 ≤ x
  · rw [tentPrimitive_of_one_le x above]
    norm_num
  rcases le_total x 0 with neg | pos
  · have xp : 0 ≤ x+1 := by linarith only [lt_of_not_ge below]
    have xm : x-1 ≤ 0 := by linarith only [neg]
    simp only [tentPrimitive,integratedPositivePart,positivePart,max_eq_right xp,max_eq_left neg,max_eq_left xm]
    constructor <;> nlinarith only [sq_nonneg (x+1),mul_nonneg xp (by linarith only [neg] : 0 ≤ 1-(x+1))]
  · have xp : 0 ≤ x+1 := by linarith only [pos]
    have xm : x-1 ≤ 0 := by linarith only [le_of_not_ge above]
    simp only [tentPrimitive,integratedPositivePart,positivePart,max_eq_right xp,max_eq_right pos,max_eq_left xm]
    have rem : 0 ≤ 1-x := sub_nonneg.mpr (le_of_not_ge above)
    constructor <;>
      nlinarith only [sq_nonneg (1-x),mul_nonneg rem (by linarith only [pos] : 0 ≤ 1-(1-x)),rem]

theorem averagedTent_abs_le (r a : Rat) (rPos : 0 < r) :
    |averagedTent r a| ≤ 1/(2*r) := by
  rw [averagedTent,abs_div,abs_of_pos (by positivity : 0 < 2*r)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨alo,ahi⟩ := tentPrimitive_in_unit (a+r)
  obtain ⟨blo,bhi⟩ := tentPrimitive_in_unit (a-r)
  exact abs_le.mpr ⟨by linarith only [alo,bhi],by linarith only [ahi,blo]⟩

theorem averagedTentSlope_abs_le (r a : Rat) (rPos : 0 < r) :
    |averagedTentSlope r a| ≤ 1 := by
  rw [averagedTentSlope,abs_div,abs_of_pos (by positivity : 0 < 2*r)]
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
  have bound := tent_lipschitz (a+r) (a-r)
  rw [show a+r-(a-r) = 2*r by ring,abs_of_pos (by positivity : 0 < 2*r)] at bound
  simpa only [one_mul] using bound

theorem averagedTent_change_abs_le (r a t : Rat) (rPos : 0 < r) (short : |t| ≤ r) :
    |averagedTent r (a+t)-averagedTent r a| ≤ 2*|t| := by
  let δ := averagedTent r (a+t)-averagedTent r a
  let d := averagedTentSlope r a
  have firstOrder := averagedTent_remainder r a t rPos
  have term : |t*d| ≤ |t| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (averagedTentSlope_abs_le r a rPos) (abs_nonneg t)).trans_eq (mul_one _)
  have quadratic : t^2/r ≤ |t| := by
    apply (div_le_iff₀ rPos).mpr
    rw [← sq_abs t,pow_two]
    exact mul_le_mul_of_nonneg_left short (abs_nonneg t)
  change |δ| ≤ _
  rw [show δ = (δ-t*d)+(t*d) by ring]
  apply (abs_add_le ..).trans
  linarith only [firstOrder,term,quadratic]

/-- A Taylor bound for one product weight, with a rational constant
that can be used to choose the sample mesh. -/
theorem averagedTent_tensor_remainder (r x y u v : Rat) (rPos : 0 < r)
    (uSmall : |u| ≤ r) (vSmall : |v| ≤ r) :
    |averagedTent r (x+u)*averagedTent r (y+v) - averagedTent r x*averagedTent r y -
      (u*averagedTentSlope r x*averagedTent r y+v*averagedTent r x*averagedTentSlope r y)| ≤
      (1/(2*r^2)+2)*(u^2+v^2) := by
  let a := averagedTent r x
  let b := averagedTent r y
  let da := averagedTent r (x+u)-a
  let db := averagedTent r (y+v)-b
  let slopeA := averagedTentSlope r x
  let slopeB := averagedTentSlope r y
  have eq : averagedTent r (x+u)*averagedTent r (y+v) - a*b -
      (u*slopeA*b+v*a*slopeB) = (da-u*slopeA)*b+a*(db-v*slopeB)+da*db := by
    dsimp only [da,db]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  have errA := averagedTent_remainder r x u rPos
  have errB := averagedTent_remainder r y v rPos
  have left : |(da-u*slopeA)*b| ≤ (u^2/r)*(1/(2*r)) := by
    rw [abs_mul]
    exact mul_le_mul errA (averagedTent_abs_le r y rPos) (abs_nonneg _) (by positivity)
  have right : |a*(db-v*slopeB)| ≤ (1/(2*r))*(v^2/r) := by
    rw [abs_mul]
    exact mul_le_mul (averagedTent_abs_le r x rPos) errB (abs_nonneg _) (by positivity)
  have cross : |da*db| ≤ 2*(u^2+v^2) := by
    rw [abs_mul]
    have prod := mul_le_mul (averagedTent_change_abs_le r x u rPos uSmall)
      (averagedTent_change_abs_le r y v rPos vSmall) (abs_nonneg _) (by positivity)
    apply prod.trans
    rw [← sq_abs u,← sq_abs v]
    nlinarith only [sq_nonneg (|u|-|v|)]
  have sumEq : u^2/r*(1/(2*r))+1/(2*r)*(v^2/r) = (1/(2*r^2))*(u^2+v^2) := by ring
  have triangle := abs_add_le ((da-u*slopeA)*b) (a*(db-v*slopeB))
  nlinarith only [triangle,left,right,cross,sumEq]

end TFNP.QuadraticKKT.StaircaseSmoothing
