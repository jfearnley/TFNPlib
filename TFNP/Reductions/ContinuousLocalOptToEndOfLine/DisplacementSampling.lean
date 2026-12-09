import TFNP.Problems.ContinuousLocalOpt.Grid

/-! # Small displacement or a Lipschitz violation in a colored grid cell -/

namespace TFNP.ContinuousLocalOpt

private theorem coordinate_square_le (p q : Point) (i : Fin 3) :
    (p i-q i)^2 ≤ squaredDistance p q := by
  fin_cases i
  · change (p 0-q 0)^2 ≤ _
    unfold squaredDistance
    linarith [sq_nonneg (p 1-q 1),sq_nonneg (p 2-q 2)]
  · change (p 1-q 1)^2 ≤ _
    unfold squaredDistance
    linarith [sq_nonneg (p 0-q 0),sq_nonneg (p 2-q 2)]
  · change (p 2-q 2)^2 ≤ _
    unfold squaredDistance
    linarith [sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1)]

private theorem component_lipschitz (L δ : Rat) (lip : 0 ≤ L) (step : 0 ≤ δ)
    (p q f g : Point) (distance : squaredDistance p q ≤ 3*δ^2)
    (holds : squaredDistance f g ≤ L^2*squaredDistance p q) (i : Fin 3) :
    |f i-g i| ≤ 2*L*δ := by
  have square := coordinate_square_le f g i
  have multiply := mul_le_mul_of_nonneg_left distance (sq_nonneg L)
  have larger : 3 * (L^2*δ^2) ≤ 4*(L^2*δ^2) := by linarith [mul_nonneg (sq_nonneg L) (sq_nonneg δ)]
  have product : L^2 * (3*δ^2) = 3*(L^2*δ^2) := by ring
  have maxSq : (2*L*δ)^2 = 4*(L^2*δ^2) := by ring
  have nonnegative : 0 ≤ 2*L*δ := by positivity
  have sq : (f i-g i)^2 ≤ (2*L*δ)^2 := by
    rw [maxSq]
    exact square.trans (holds.trans (multiply.trans (product ▸ larger)))
  exact (sq_le_sq₀ (abs_nonneg _) nonnegative).mp (by simpa only [sq_abs] using sq)

/-- A panchromatic cell gives an approximate fixed point at its designated
vertex whenever the supplied local Lipschitz tests for the update pass. -/
theorem displacedCell_distance (L δ : Rat) (lip : 0 ≤ L) (step : 0 ≤ δ)
    (p z : Point) (lower upper : Fin 3 → Point) (update : Point → Point)
    (nearLow : ∀ i, |p i - lower i i| ≤ δ)
    (nearHigh : ∀ i, |p i - upper i i| ≤ δ)
    (distanceLow : ∀ i, squaredDistance p (lower i) ≤ 3*δ^2)
    (distanceHigh : ∀ i, squaredDistance p (upper i) ≤ 3*δ^2)
    (holdsLow : ∀ i, squaredDistance (update p) (update (lower i)) ≤ L^2*squaredDistance p (lower i))
    (holdsHigh : ∀ i, squaredDistance (update p) (update (upper i)) ≤ L^2*squaredDistance p (upper i))
    (lowSign : ∀ i, lower i i ≤ (update (lower i)) i)
    (highSign : ∀ i, (update (upper i)) i ≤ upper i i + δ)
    (same : z = update p) :
    squaredDistance p z ≤ 3*(2*(L+1)*δ)^2 := by
  subst z
  have each (i : Fin 3) : |p i-(update p) i| ≤ 2*(L+1)*δ := by
    have lo := abs_le.mp (nearLow i)
    have hi := abs_le.mp (nearHigh i)
    have loIm := abs_le.mp (component_lipschitz L δ lip step p (lower i) (update p) (update (lower i))
      (distanceLow i) (holdsLow i) i)
    have hiIm := abs_le.mp (component_lipschitz L δ lip step p (upper i) (update p) (update (upper i))
      (distanceHigh i) (holdsHigh i) i)
    rw [abs_le,show 2*(L+1)*δ = 2*L*δ+2*δ by ring]
    constructor <;> linarith [lowSign i,highSign i]
  have bounds (i : Fin 3) : (p i-(update p) i)^2 ≤ (2*(L+1)*δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (each i) 2
  unfold squaredDistance
  linarith [bounds 0,bounds 1,bounds 2]

theorem displacedCell_witness (ε L δ : Rat) (epsilon : 0 < ε) (lip : 0 ≤ L) (step : 0 ≤ δ)
    (small : 4*L*(L+1)*δ ≤ ε) (potential : Point → Rat) (p q : Point)
    (near : squaredDistance p q ≤ 3*(2*(L+1)*δ)^2) :
    potential p - ε ≤ potential q ∨
      L^2*squaredDistance p q < (potential p-potential q)^2 := by
  by_cases localOpt : potential p-ε ≤ potential q
  · exact Or.inl localOpt
  · right
    have gap : ε < potential p-potential q := by linarith
    have gapSq := pow_lt_pow_left₀ (n := 2) gap epsilon.le (by decide)
    have scaled := mul_le_mul_of_nonneg_left near (sq_nonneg L)
    have square := pow_le_pow_left₀ (show 0 ≤ 4*L*(L+1)*δ by positivity) small 2
    let R := L^2*(2*(L+1)*δ)^2
    have prod : L^2 * (3*(2*(L+1)*δ)^2) = 3*R := by dsimp [R]; ring
    have twice : (4*L*(L+1)*δ)^2 = 4*R := by dsimp [R]; ring
    have nonnegative : 0 ≤ R := by dsimp [R]; positivity
    rw [prod] at scaled
    rw [twice] at square
    linarith

end TFNP.ContinuousLocalOpt
