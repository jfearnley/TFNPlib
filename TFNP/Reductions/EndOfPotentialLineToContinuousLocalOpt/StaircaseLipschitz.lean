import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseNormalization

/-! # Euclidean Lipschitz bounds for the normalized staircase functions -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine ContinuousLocalOpt

def staircaseLipschitz (side : Nat) : ℚ := 8*((side : ℚ)+1)

private theorem abs_scaled_sub (s x y : ℚ) (s0 : 0 ≤ s) : |s*x-s*y| = s*|x-y| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg s0]

private theorem staircaseClip_lipschitz (side : Nat) (a b : ℚ) :
    |staircaseClip side a-staircaseClip side b| ≤ |a-b| := by
  have ordered (l r : ℚ) (le : l ≤ r) : staircaseClip side l ≤ staircaseClip side r ∧
      staircaseClip side r-staircaseClip side l ≤ r-l := by
    have monotone : min (side : ℚ) l ≤ min (side : ℚ) r := min_le_min le_rfl le
    have cap : min (side : ℚ) r-min (side : ℚ) l ≤ r-l := by
      by_cases within : l ≤ (side : ℚ)
      · rw [min_eq_right within]
        linarith only [min_le_right (side : ℚ) r]
      · rw [min_eq_left (le_of_not_ge within)]
        linarith only [min_le_left (side : ℚ) r,le]
    unfold staircaseClip
    refine ⟨max_le_max le_rfl monotone,?_⟩
    by_cases afterZero : 0 ≤ min (side : ℚ) l
    · rw [max_eq_right afterZero,max_eq_right (afterZero.trans monotone)]
      exact cap
    · rw [max_eq_left (le_of_not_ge afterZero)]
      by_cases rightZero : 0 ≤ min (side : ℚ) r
      · rw [max_eq_right rightZero]
        linarith only [cap,lt_of_not_ge afterZero]
      · rw [max_eq_left (le_of_not_ge rightZero),sub_self]
        exact sub_nonneg.mpr le
  rcases le_total a b with ab | ba
  · obtain ⟨mono,bound⟩ := ordered a b ab
    rw [abs_sub_comm (staircaseClip side a),abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr mono),
      abs_of_nonneg (sub_nonneg.mpr ab)]
    exact bound
  · obtain ⟨mono,bound⟩ := ordered b a ba
    rw [abs_of_nonneg (sub_nonneg.mpr mono),abs_of_nonneg (sub_nonneg.mpr ba)]
    exact bound

private theorem squared_abs_sum (a b : ℚ) : (|a|+|b|)^2 ≤ 2*(a^2+b^2) := by
  have sum := sq_nonneg (|a|-|b|)
  rw [← sq_abs a,← sq_abs b]
  nlinarith only [sum]

private theorem square_of_abs_le (a b : ℚ) (bound : |a| ≤ b) : a^2 ≤ b^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) bound 2

private theorem normalizedPotential_l1 (x : EndOfPotentialLine.Instance) (p q : Point)
    (pCube : InCube p) (qCube : InCube q) :
    |normalizedStaircasePotential x p-normalizedStaircasePotential x q| ≤
      (2*(staircaseSide x : ℚ))*(|p 0-q 0|+|p 1-q 1|) := by
  let side := staircaseSide x
  let path := staircasePicture x
  let cap := staircaseHeightLimit side
  let height := staircaseHeight side path
  have side0 : (0 : ℚ) ≤ side := Nat.cast_nonneg _
  have capPos : 0 < cap := staircaseHeightLimit_pos side
  have h := cartesianGrid_lipschitz (boundedHeightSample side path) cap (boundedHeightSample_bound side path)
    (side*p 0) (side*p 1) (side*q 0) (side*q 1)
  rw [boundedHeight_on side path _ _ (staircaseSide_pos x) (scaledPoint_in_box side p pCube),
    boundedHeight_on side path _ _ (staircaseSide_pos x) (scaledPoint_in_box side q qCube),
    abs_scaled_sub _ _ _ side0,abs_scaled_sub _ _ _ side0] at h
  change |(1-height (side*p 0) (side*p 1)/cap)-(1-height (side*q 0) (side*q 1)/cap)| ≤ _
  rw [show (1-height (side*p 0) (side*p 1)/cap)-(1-height (side*q 0) (side*q 1)/cap) =
    (height (side*q 0) (side*q 1)-height (side*p 0) (side*p 1))/cap by ring,
    abs_div,abs_of_pos capPos,abs_sub_comm]
  apply (div_le_iff₀ capPos).mpr
  exact h.trans_eq (by ring)

theorem normalizedStaircasePotential_lipschitz (x : EndOfPotentialLine.Instance) (p q : Point)
    (pCube : InCube p) (qCube : InCube q) :
    (normalizedStaircasePotential x p-normalizedStaircasePotential x q)^2 ≤
      staircaseLipschitz (staircaseSide x)^2*squaredDistance p q := by
  let side := staircaseSide x
  let square := (p 0-q 0)^2+(p 1-q 1)^2
  have square0 : 0 ≤ square := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have side0 : (0 : ℚ) ≤ side := Nat.cast_nonneg _
  have gain := square_of_abs_le _ _ (normalizedPotential_l1 x p q pCube qCube)
  have l1 := mul_le_mul_of_nonneg_left (squared_abs_sum (p 0-q 0) (p 1-q 1)) (sq_nonneg (2*(side : ℚ)))
  have L := show (2*(side : ℚ))^2*2 ≤ staircaseLipschitz side^2 by
    unfold staircaseLipschitz
    nlinarith only [side0,sq_nonneg (side : ℚ)]
  have scaled := mul_le_mul_of_nonneg_right L square0
  have last := mul_nonneg (sq_nonneg (staircaseLipschitz side)) (sq_nonneg (p 2-q 2))
  change (_-_)^2 ≤ staircaseLipschitz side^2*(square+(p 2-q 2)^2)
  change _ ≤ (2*(side : ℚ))^2*(2*square) at l1
  nlinarith only [gain,l1,scaled,last]

private theorem normalizedUpdate_l1 (x : EndOfPotentialLine.Instance) (p q : Point) :
    |normalizedStaircaseUpdate x p 0-normalizedStaircaseUpdate x q 0| ≤ 3*(|p 0-q 0|+|p 1-q 1|) ∧
    |normalizedStaircaseUpdate x p 1-normalizedStaircaseUpdate x q 1| ≤ 3*(|p 0-q 0|+|p 1-q 1|) := by
  let side := staircaseSide x
  let path := staircasePicture x
  let δ := staircaseStepSize side
  let v : Point → ℚ × ℚ := fun p => staircaseVelocity path (side*p 0) (side*p 1)
  let distance := |p 0-q 0|+|p 1-q 1|
  have sidePos : (0 : ℚ) < side := by exact_mod_cast staircaseSide_pos x
  have δ0 := (staircaseStepSize_pos side).le
  have δ1 := staircaseStepSize_le_one side
  have vel := staircaseVelocity_lipschitz path (side*q 0) (side*q 1) (side*p 0) (side*p 1)
  change |(v p).1-(v q).1| ≤ 2*(|side*p 0-side*q 0|+|side*p 1-side*q 1|) ∧
    |(v p).2-(v q).2| ≤ 2*(|side*p 0-side*q 0|+|side*p 1-side*q 1|) at vel
  rw [abs_scaled_sub _ _ _ sidePos.le,abs_scaled_sub _ _ _ sidePos.le] at vel
  have coord (a b speedA speedB : ℚ) (base : |a-b| ≤ distance)
      (changeBound : |speedA-speedB| ≤ 2*((side : ℚ)*|p 0-q 0|+side*|p 1-q 1|)) :
      |staircaseClip side (side*a+δ*speedA)/side-staircaseClip side (side*b+δ*speedB)/side| ≤ 3*distance := by
    rw [← sub_div,abs_div,abs_of_pos sidePos]
    apply (div_le_iff₀ sidePos).mpr
    apply (staircaseClip_lipschitz side _ _).trans
    rw [show (side : ℚ)*a+δ*speedA-(side*b+δ*speedB) = side*(a-b)+δ*(speedA-speedB) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos sidePos,abs_of_nonneg δ0]
    have plain := mul_le_mul_of_nonneg_left base sidePos.le
    have moving := mul_le_mul_of_nonneg_left changeBound δ0
    have travel := mul_le_mul_of_nonneg_right δ1 (by positivity :
      0 ≤ 2*((side : ℚ)*|p 0-q 0|+side*|p 1-q 1|))
    dsimp only [distance] at plain ⊢
    nlinarith only [plain,moving,travel]
  exact ⟨coord (p 0) (q 0) (v p).1 (v q).1 (by dsimp only [distance]; linarith only [abs_nonneg (p 1-q 1)]) vel.1,
    coord (p 1) (q 1) (v p).2 (v q).2 (by dsimp only [distance]; linarith only [abs_nonneg (p 0-q 0)]) vel.2⟩

theorem normalizedStaircaseUpdate_lipschitz (x : EndOfPotentialLine.Instance) (p q : Point) :
    squaredDistance (normalizedStaircaseUpdate x p) (normalizedStaircaseUpdate x q) ≤
      staircaseLipschitz (staircaseSide x)^2*squaredDistance p q := by
  let side := staircaseSide x
  let square := (p 0-q 0)^2+(p 1-q 1)^2
  let d := square+(p 2-q 2)^2
  have d0 : 0 ≤ d := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have side0 : (0 : ℚ) ≤ side := Nat.cast_nonneg _
  have cubeBound : 36 ≤ staircaseLipschitz side^2 := by
    unfold staircaseLipschitz
    nlinarith only [side0,sq_nonneg (side : ℚ)]
  have scaled := mul_le_mul_of_nonneg_right cubeBound d0
  obtain ⟨first,second⟩ := normalizedUpdate_l1 x p q
  have sqFirst := square_of_abs_le _ _ first
  have sqSecond := square_of_abs_le _ _ second
  have l1 := squared_abs_sum (p 0-q 0) (p 1-q 1)
  have third : ∀ p : Point, normalizedStaircaseUpdate x p 2 = p 2 := fun _ => rfl
  unfold squaredDistance
  rw [third,third]
  change _ ≤ staircaseLipschitz side^2*d
  dsimp only [d,square] at scaled ⊢
  nlinarith only [sqFirst,sqSecond,l1,scaled,sq_nonneg (p 2-q 2)]

end TFNP.MeteredSubdivision
