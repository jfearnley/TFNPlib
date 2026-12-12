import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePlaneEncoding

/-! # Bounds for decoder noise and rescaled plane offsets -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa

theorem oracle_perturbation_budget (o : MesaOracle) (noise : Rat) (nonneg : 0 ≤ noise)
    (small : 67108864*(((2^o.coefficientWidth.length : Nat) : Rat)+1)^2*noise ≤ 1) :
    (4096*((2^o.addressWidth.length : Nat) : Rat)^2)*noise ≤ 1 ∧ noise ≤ 1/1024 ∧
      1024*((2^o.coefficientWidth.length : Nat) : Rat)*noise ≤ (meshSize o.scale.intervals)^2/65536 := by
  let cap := ((2^o.coefficientWidth.length : Nat) : Rat)
  let count := ((2^o.addressWidth.length : Nat) : Rat)
  let n := (o.scale.intervals : Rat)
  let w := (o.scale.precision : Rat)
  have countOne : 1 ≤ count := by dsimp only [count]; exact_mod_cast Nat.two_pow_pos o.addressWidth.length
  have nPos : 0 < n := by dsimp only [n]; exact_mod_cast mesaScale_intervals_pos o
  have wOne : 1 ≤ w := by dsimp only [w]; exact_mod_cast mesaScale_precision_pos o
  have capEq : cap = 256*count*w := by
    simp only [cap,count,w,mesaOracle_capacity,mesaOracle_offset,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have capCount : count ≤ cap := by
    rw [capEq]
    have h := mul_le_mul_of_nonneg_left wOne (by linarith only [countOne] : 0 ≤ 256*count)
    linarith only [h,countOne]
  have capOne : 1 ≤ cap := countOne.trans capCount
  have capW : w ≤ cap := by
    rw [capEq]
    have h := mul_le_mul_of_nonneg_right countOne (show 0 ≤ w by linarith only [wOne])
    nlinarith only [h,wOne]
  have largePrecision : 16384*n^2 ≤ w := by dsimp only [n,w]; exact_mod_cast mesaScale_precision_ge o
  have nSq : n^2 ≤ cap := by linarith only [largePrecision,capW,sq_nonneg n]
  have capSquare : cap^2 ≤ (cap+1)^2 := by
    exact pow_le_pow_left₀ (by linarith only [capOne]) (by linarith) 2
  have countSquare : count^2 ≤ (cap+1)^2 :=
    pow_le_pow_left₀ (by linarith only [countOne]) (capCount.trans (by linarith)) 2
  have oneSquare : 1 ≤ (cap+1)^2 := by nlinarith only [capOne,sq_nonneg cap]
  have first := mul_le_mul_of_nonneg_right countSquare nonneg
  have second := mul_le_mul_of_nonneg_right oneSquare nonneg
  have third := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left nSq (by linarith only [capOne] : 0 ≤ cap)).trans (by simpa only [pow_two] using capSquare))
    nonneg
  change 67108864*(cap+1)^2*noise ≤ 1 at small
  change (4096*count^2)*noise ≤ 1 ∧ noise ≤ 1/1024 ∧ 1024*cap*noise ≤ (1/n)^2/65536
  refine ⟨by nlinarith only [first,small,mul_nonneg (sq_nonneg (cap+1)) nonneg],
    by nlinarith only [second,small],?_⟩
  have eq : (1/n)^2/65536 = 1/(65536*n^2) := by field_simp
  rw [eq]
  apply (le_div_iff₀ (by positivity : 0 < 65536*n^2)).mpr
  nlinarith only [third,small]

end TFNP.QuadraticKKT.StaircaseSmoothing
