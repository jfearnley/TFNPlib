import TFNP.Problems.ContinuousLocalOpt
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-! # Polynomial precision for extracting a CLS answer from a Kuhn cell -/

namespace TFNP.ContinuousLocalOpt

open LinearSystem

def displacementMesh (d : InstanceData) : Nat :=
  let L := d.lipschitz.numerator.natAbs+1
  1+4*L*L*d.epsilon.denominator

theorem displacementMesh_pos (d : InstanceData) : 0 < displacementMesh d := by
  change 0 < 1 + _
  omega

private theorem lipschitz_le_field (r : Rational) (valid : r.valid = true) (ln : 0 ≤ r.numerator) :
    r.toRat ≤ (r.numerator.natAbs : Rat) := by
  have den := ((Rational.valid_iff r).mp valid).1
  have dPos : (0 : Rat) < r.denominator := by exact_mod_cast den
  have dOne : (1 : Rat) ≤ r.denominator := by exact_mod_cast den
  rw [Rational.toRat_eq_div,(div_le_iff₀ dPos),Nat.cast_natAbs,Int.cast_abs,
    abs_of_nonneg (show (0 : Rat) ≤ r.numerator by exact_mod_cast ln)]
  exact le_mul_of_one_le_right (by exact_mod_cast ln) dOne

theorem displacementMesh_bound (d : InstanceData) (εValid : d.epsilon.valid = true)
    (εPositive : 0 < d.epsilon.numerator) (lipValid : d.lipschitz.valid = true)
    (lipNonneg : 0 ≤ d.lipschitz.numerator) :
    4*d.lipschitz.toRat*(d.lipschitz.toRat+1)*(1/(displacementMesh d : Rat)) ≤ d.epsilon.toRat := by
  let a := (d.lipschitz.numerator.natAbs : Rat)+1
  let L := d.lipschitz.toRat
  let ε := d.epsilon.toRat
  let E := (d.epsilon.denominator : Rat)
  let m := (displacementMesh d : Rat)
  have lp : 0 ≤ L := by
    rw [← Rat.num_nonneg,(Rational.fields_of_valid _ lipValid).1]
    exact lipNonneg
  have eps : 0 < ε := by
    rw [← Rat.num_pos,(Rational.fields_of_valid _ εValid).1]
    exact εPositive
  have up : L+1 ≤ a := by
    have upper := lipschitz_le_field d.lipschitz lipValid lipNonneg
    dsimp only [L,a]
    linarith
  have p : L ≤ a := by linarith
  have EPos : 0 < E := by
    change (0 : Rat) < (d.epsilon.denominator : Rat)
    exact_mod_cast ((Rational.valid_iff d.epsilon).mp εValid).1
  have mPos : 0 < m := by
    change (0 : Rat) < (displacementMesh d : Rat)
    exact_mod_cast displacementMesh_pos d
  have Eε : 1 ≤ E*ε := by
    have numerator : (1 : Rat) ≤ d.epsilon.numerator := by
      exact_mod_cast (show (1 : Int) ≤ d.epsilon.numerator by omega)
    change (1 : Rat) ≤ (d.epsilon.denominator : Rat) * d.epsilon.toRat
    rw [Rational.toRat_eq_div,mul_comm,div_mul_cancel₀ _ EPos.ne']
    exact numerator
  have four : 0 ≤ (4 : Rat) := by norm_num
  have product : 4*L*(L+1) ≤ 4*a*a :=
    mul_le_mul (mul_le_mul_of_nonneg_left p four) up (by positivity) (by positivity)
  have needed : 4*a*a ≤ m*ε := by
    have scaled := mul_le_mul_of_nonneg_left Eε (show 0 ≤ 4*a*a by positivity)
    have mEq : m = 1+4*a*a*E := by
      unfold m displacementMesh a E
      push_cast
      rfl
    rw [mEq]
    nlinarith
  change 4*L*(L+1)*(1/m) ≤ ε
  rw [← mul_div_assoc,mul_one,div_le_iff₀ mPos,mul_comm ε]
  exact product.trans needed

def displacementGridTicks (d : InstanceData) : List Unit :=
  let a := magnitudeWidth d.lipschitz.numerator.natAbs
  let b := magnitudeWidth d.epsilon.denominator
  [(),(),(),(),(),(),()] ++ a ++ a ++ b

private theorem magnitude_fits (n : Nat) : n < 2^(magnitudeWidth n).length := by
  rw [magnitudeWidth]
  split
  · rename_i zero
    simp [zero]
  · rw [List.length_cons,pow_succ]
    have small := magnitude_fits (n/2)
    omega
termination_by n

theorem displacementGridTicks_fits (d : InstanceData) :
    3*displacementMesh d < 2^(displacementGridTicks d).length := by
  let a := (magnitudeWidth d.lipschitz.numerator.natAbs).length
  let b := (magnitudeWidth d.epsilon.denominator).length
  let A := d.lipschitz.numerator.natAbs+1
  let E := d.epsilon.denominator
  have aFit : A ≤ 2^a := magnitude_fits _
  have bFit : E ≤ 2^b := (magnitude_fits _).le
  have prod : A*A*E ≤ (2^a*2^a)*2^b := Nat.mul_le_mul (Nat.mul_le_mul aFit aFit) bFit
  have pos : 1 ≤ (2 : Nat)^a*2^a*2^b := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have width : (displacementGridTicks d).length = 7+a+a+b := by
    simp only [displacementGridTicks,List.length_append,List.length_cons,List.length_nil,a,b]
  rw [width,pow_add,pow_add,pow_add,show (2 : Nat)^7 = 128 by decide]
  calc
    3*displacementMesh d = 3+12*(A*A*E) := by unfold displacementMesh A E; ring
    _ < 128*(2^a*2^a*2^b) := by omega
    _ = _ := by ring

ptime_compile displacementMesh
ptime_compile displacementGridTicks

end TFNP.ContinuousLocalOpt
