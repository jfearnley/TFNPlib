module

public import TFNP.Data.RationalDenominator
import Mathlib.Tactic

/-! # Scaling rationals by a common denominator -/

namespace TFNP.LinearSystem

@[expose] public section

def scaleToInteger (denominator : Nat) (coefficient : Rat) : Int :=
  coefficient.num * Int.ofNat (denominator / coefficient.den)

theorem scaleToInteger_correct (denominator : Nat) (q : Rat) (divides : q.den ∣ denominator) :
    (scaleToInteger denominator q : Rat) = (denominator : Rat) * q := by
  have denPos : (0 : Rat) < q.den := by exact_mod_cast q.den_pos
  have product : (↑(denominator / q.den) : Rat) * q.den = denominator := by
    exact_mod_cast Nat.div_mul_cancel divides
  have quot := (eq_div_iff denPos.ne').mpr product
  unfold scaleToInteger
  rw [Int.cast_mul]
  change (q.num : Rat) * ((denominator / q.den : Nat) : Rat) = _
  rw [quot, ← mul_div_assoc, mul_comm (q.num : Rat), mul_div_assoc, Rat.num_div_den]

theorem scaleToInteger_le (denominator : Nat) (q : Rat) :
    (scaleToInteger denominator q).natAbs ≤ q.num.natAbs * denominator := by
  rw [scaleToInteger, Int.natAbs_mul]
  change q.num.natAbs * (denominator / q.den) ≤ _
  exact Nat.mul_le_mul_left _ (Nat.div_le_self ..)

end

end TFNP.LinearSystem
