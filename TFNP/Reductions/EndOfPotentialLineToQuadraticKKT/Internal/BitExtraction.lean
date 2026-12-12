import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedArithmetic

/-!
# Extracting a bit in the presence of perturbations

The clipping gate agrees with the binary threshold away from the
transition interval. The next gate doubles the fractional remainder
after subtracting the decoded bit. Its error is at most twice the
incoming error plus its own perturbation.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

noncomputable def leadingBit (x : Rat) : Bool := decide (1/2 ≤ x)

noncomputable def leadingRemainder (x : Rat) : Rat := 2*x-bit (leadingBit x)

theorem leadingRemainder_in_unit (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ leadingRemainder x ∧ leadingRemainder x ≤ 1 := by
  by_cases right : 1/2 ≤ x
  · simp only [leadingRemainder,leadingBit,decide_eq_true right,bit,↓reduceIte]
    exact ⟨by linarith only [right],by linarith only [hi]⟩
  · have left := lt_of_not_ge right
    simp only [leadingRemainder,leadingBit,decide_eq_false right,bit,Bool.false_eq_true,↓reduceIte,sub_zero]
    exact ⟨by positivity,by linarith only [left]⟩

def bitTestGate (input : Nat) (gain bias : Rational) : AffineGate :=
  ⟨input,0,gain,⟨0,1⟩,bias⟩

def remainderGate (input flag : Nat) : AffineGate :=
  ⟨input,flag,⟨2,1⟩,⟨-1,1⟩,⟨0,1⟩⟩

theorem bitTestGate_exact (input : Nat) (gain bias : Rational) (y : Nat → Rat)
    (ideal error margin offset perturbation : Rat)
    (positive : 0 ≤ gain.toRat) (biasEq : bias.toRat = -(gain.toRat/2))
    (close : |y input-ideal| ≤ error) (safe : margin ≤ |ideal-1/2|)
    (offsetBound : |offset| ≤ perturbation) (separates : 1+perturbation ≤ gain.toRat*(margin-error)) :
    clip ((bitTestGate input gain bias).value y offset) = bit (leadingBit ideal) := by
  have zero : (⟨0,1⟩ : Rational).toRat = 0 := by norm_num [Rational.toRat_eq_div]
  have expression : (bitTestGate input gain bias).value y offset =
      gain.toRat*(y input-1/2)+offset := by
    unfold bitTestGate AffineGate.value AffineGate.linear
    dsimp only
    rw [zero,biasEq]
    ring
  rw [expression]
  by_cases right : 1/2 ≤ ideal
  · rw [abs_of_nonneg (sub_nonneg.mpr right)] at safe
    have lower : margin-error ≤ y input-1/2 := by linarith only [(abs_le.mp close).1,safe]
    have test := mul_le_mul_of_nonneg_left lower positive
    have clips : 1 ≤ gain.toRat*(y input-1/2)+offset :=
      by linarith only [test,separates,(abs_le.mp offsetBound).1]
    simp only [leadingBit,decide_eq_true right,bit,↓reduceIte,clip,min_eq_left clips,max_eq_right zero_le_one]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge right))] at safe
    have upper : y input-1/2 ≤ -(margin-error) := by linarith only [(abs_le.mp close).2,safe]
    have test := mul_le_mul_of_nonneg_left upper positive
    have clips : gain.toRat*(y input-1/2)+offset ≤ 0 :=
      by linarith only [test,separates,(abs_le.mp offsetBound).2]
    simp only [leadingBit,decide_eq_false right,bit,Bool.false_eq_true,↓reduceIte,clip,
      max_eq_left ((min_le_right ..).trans clips)]

theorem remainderGate_error (input flag : Nat) (y : Nat → Rat) (ideal error offset perturbation : Rat)
    (lo : 0 ≤ ideal) (hi : ideal ≤ 1) (decoded : y flag = bit (leadingBit ideal))
    (close : |y input-ideal| ≤ error) (offsetBound : |offset| ≤ perturbation) :
    |clip ((remainderGate input flag).value y offset)-leadingRemainder ideal| ≤ 2*error+perturbation := by
  have inUnit := leadingRemainder_in_unit ideal lo hi
  have fixed : clip (leadingRemainder ideal) = leadingRemainder ideal :=
    by simp [clip,min_eq_right inUnit.2,max_eq_right inUnit.1]
  rw [← fixed]
  apply (clip_distance ..).trans
  have expression : (remainderGate input flag).value y offset-leadingRemainder ideal =
      2*(y input-ideal)+offset := by
    unfold remainderGate AffineGate.value AffineGate.linear leadingRemainder
    dsimp only
    rw [decoded]
    norm_num [Rational.toRat_eq_div]
    ring
  rw [expression]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0 : Rat) ≤ 2)]
  linarith only [close,offsetBound]

end TFNP.QuadraticKKT.Backpropagation
