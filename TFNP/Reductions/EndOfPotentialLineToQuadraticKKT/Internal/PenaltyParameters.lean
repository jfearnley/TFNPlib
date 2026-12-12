import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Backpropagation

/-! # Choose the gate penalty and a uniform perturbation budget -/

namespace TFNP.QuadraticKKT.Backpropagation

def AffineGate.numeratorSize (g : AffineGate) : Nat :=
  g.leftWeight.numerator.natAbs+g.rightWeight.numerator.natAbs+g.bias.numerator.natAbs

def penaltySize (gates : List AffineGate) : Nat :=
  2+(gates.map AffineGate.numeratorSize).sum

def penaltyParameters (input : Nat × List AffineGate) : List AffineGate × Rational × Rational :=
  let k := penaltySize input.2
  let stretch := (k+1)*(input.1+1)
  (input.2,⟨k,1⟩,⟨1,268435456*stretch*stretch⟩)

private theorem toRat_abs_le_numerator (q : Rational) :
    |q.toRat| ≤ (q.numerator.natAbs : Rat) := by
  by_cases den : q.denominator = 0
  · simp [Rational.toRat_eq_div,den]
  · have denOne : (1 : Rat) ≤ q.denominator := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr den
    have denPos : (0 : Rat) < q.denominator := zero_lt_one.trans_le denOne
    rw [Rational.toRat_eq_div,abs_div,abs_of_pos denPos]
    have absValue : |(q.numerator : Rat)| = (q.numerator.natAbs : Rat) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [absValue]
    exact div_le_self (Nat.cast_nonneg _) denOne

theorem penaltySize_bounds (gates : List AffineGate) (g : AffineGate) (member : g ∈ gates) :
    g.coefficientSize+|g.bias.toRat| ≤ (penaltySize gates : Rat) := by
  have scalar : g.numeratorSize ≤ penaltySize gates := by
    have m : g.numeratorSize ∈ gates.map AffineGate.numeratorSize := List.mem_map.mpr ⟨g,member,rfl⟩
    have h := List.le_sum_of_mem m
    unfold penaltySize
    omega
  have castScalar : (g.numeratorSize : Rat) ≤ penaltySize gates := by exact_mod_cast scalar
  unfold AffineGate.numeratorSize at castScalar
  push_cast at castScalar
  unfold AffineGate.coefficientSize
  linarith only [toRat_abs_le_numerator g.leftWeight,toRat_abs_le_numerator g.rightWeight,
    toRat_abs_le_numerator g.bias,castScalar]

theorem penaltyParameters_properties (cap : Nat) (gates : List AffineGate) :
    let output := penaltyParameters (cap,gates)
    let k := output.2.1
    let decay := output.2.2
    0 < k.denominator ∧ 0 < decay.denominator ∧ 0 < k.toRat ∧ 0 < decay.toRat ∧
      (∀ g ∈ gates, g.coefficientSize+|g.bias.toRat| ≤ k.toRat) ∧
      decay.toRat*(1+k.toRat) ≤ 1 ∧ 7*decay.toRat < 1 ∧
      6*k.toRat*(decay.toRat*(1+k.toRat)) ≤ 1 ∧
      67108864*((cap : Rat)+1)^2*(4*decay.toRat) ≤ 1 := by
  let out := penaltyParameters (cap,gates)
  let kr := out.2.1
  let decay := out.2.2
  let k := (penaltySize gates : Rat)
  let b := (cap : Rat)+1
  have kTwo : 2 ≤ k := by
    dsimp only [k]
    exact_mod_cast (show 2 ≤ penaltySize gates by unfold penaltySize; omega)
  have bOne : 1 ≤ b := by
    dsimp only [b]
    have nonneg : (0 : Rat) ≤ cap := Nat.cast_nonneg _
    linarith only [nonneg]
  have tPos : 0 < 1+k := by linarith only [kTwo]
  have bPos : 0 < b := zero_lt_one.trans_le bOne
  have dDen : 0 < decay.denominator := by dsimp only [decay,out,penaltyParameters]; positivity
  have kEq : kr.toRat = k := by
    simp only [kr,out,penaltyParameters,k,Rational.toRat_eq_div,Int.cast_natCast,Nat.cast_one,div_one]
  have dEq : decay.toRat = 1/(268435456*(1+k)^2*b^2) := by
    simp only [decay,out,penaltyParameters,k,b,Rational.toRat_eq_div,Int.cast_one,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    congr 1
    ring
  have bSquare : 1 ≤ b^2 := by nlinarith only [bOne,sq_nonneg (b-1)]
  let den := 268435456*(1+k)^2*b^2
  have denEq : den = 268435456*((1+k)^2*b^2) := by dsimp only [den]; ring
  have denPos : 0 < den := by dsimp only [den]; positivity
  change 0 < kr.denominator ∧ 0 < decay.denominator ∧ 0 < kr.toRat ∧ 0 < decay.toRat ∧
    (∀ g ∈ gates, g.coefficientSize+|g.bias.toRat| ≤ kr.toRat) ∧
    decay.toRat*(1+kr.toRat) ≤ 1 ∧ 7*decay.toRat < 1 ∧
    6*kr.toRat*(decay.toRat*(1+kr.toRat)) ≤ 1 ∧ 67108864*b^2*(4*decay.toRat) ≤ 1
  rw [kEq,dEq]
  change 0 < kr.denominator ∧ 0 < decay.denominator ∧ 0 < k ∧ 0 < 1/den ∧
    (∀ g ∈ gates, g.coefficientSize+|g.bias.toRat| ≤ k) ∧
    (1/den)*(1+k) ≤ 1 ∧ 7*(1/den) < 1 ∧
    6*k*((1/den)*(1+k)) ≤ 1 ∧ 67108864*b^2*(4*(1/den)) ≤ 1
  have square : 1 ≤ (1+k)^2 := by nlinarith only [kTwo,sq_nonneg k]
  have bFactor := mul_le_mul_of_nonneg_left bSquare (sq_nonneg (1+k))
  have kFactor := mul_le_mul_of_nonneg_right square (sq_nonneg b)
  refine ⟨by change 0 < (1 : Nat); decide,dDen,by linarith only [kTwo],div_pos zero_lt_one denPos,penaltySize_bounds gates,?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_one denPos,denEq]
    nlinarith only [bFactor,sq_nonneg k,kTwo]
  · rw [mul_one_div,div_lt_one denPos,denEq]
    nlinarith only [bFactor,square]
  · rw [div_mul_eq_mul_div,one_mul,← mul_div_assoc,div_le_one denPos,denEq]
    nlinarith only [bFactor,sq_nonneg k,kTwo]
  · rw [mul_one_div,← mul_div_assoc,div_le_one denPos,denEq]
    nlinarith only [kFactor,sq_nonneg b]

end TFNP.QuadraticKKT.Backpropagation
