import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BranchRealization
import TFNP.Data.Circuit.BooleanArithmetic

/-!
# Arithmetic on the interior of the clipping interval

The comparator constructions push perturbations into the affine pieces
of a minimum or maximum. The bit product preserves the slope of its
real-valued operand when the bit is one, and saturates at zero
otherwise.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

private theorem clip_eq_of_unit (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) : clip x = x := by
  unfold clip
  rw [min_eq_right hi,max_eq_right lo]

private theorem compare_upper (a b e : Rat) (aRange : 1/8 ≤ a ∧ a ≤ 7/8)
    (bRange : 1/8 ≤ b ∧ b ≤ 7/8) (eBound : |e| ≤ 1/32) : a - b + e ≤ 1 :=
  by linarith only [aRange.2,bRange.1,(abs_le.mp eBound).2]

theorem clippedMaximum (a b e f : Rat) (aRange : 1/8 ≤ a ∧ a ≤ 7/8)
    (bRange : 1/8 ≤ b ∧ b ≤ 7/8) (eBound : |e| ≤ 1/32) (fBound : |f| ≤ 1/32) :
    clip (b+clip (a-b+e)+f) = max (a+e+f) (b+f) := by
  have compare : clip (a-b+e) = max 0 (a-b+e) := by
    unfold clip
    rw [min_eq_right (compare_upper a b e aRange bRange eBound)]
  rw [compare]
  rcases le_total (a-b+e) 0 with below | above
  · rw [max_eq_left below,add_zero,max_eq_right (by linarith : a+e+f ≤ b+f)]
    exact clip_eq_of_unit _ (by linarith only [bRange.1,(abs_le.mp fBound).1])
      (by linarith only [bRange.2,(abs_le.mp fBound).2])
  · rw [max_eq_right above,max_eq_left (by linarith : b+f ≤ a+e+f)]
    rw [show b+(a-b+e)+f = a+e+f by ring]
    exact clip_eq_of_unit _ (by linarith only [aRange.1,(abs_le.mp eBound).1,(abs_le.mp fBound).1])
      (by linarith only [aRange.2,(abs_le.mp eBound).2,(abs_le.mp fBound).2])

theorem clippedMinimum (a b e f : Rat) (aRange : 1/8 ≤ a ∧ a ≤ 7/8)
    (bRange : 1/8 ≤ b ∧ b ≤ 7/8) (eBound : |e| ≤ 1/32) (fBound : |f| ≤ 1/32) :
    clip (b-clip (b-a+e)+f) = min (a-e+f) (b+f) := by
  have compare : clip (b-a+e) = max 0 (b-a+e) := by
    unfold clip
    rw [min_eq_right (compare_upper b a e bRange aRange eBound)]
  rw [compare]
  rcases le_total (b-a+e) 0 with below | above
  · rw [max_eq_left below,sub_zero,min_eq_right (by linarith : b+f ≤ a-e+f)]
    exact clip_eq_of_unit _ (by linarith only [bRange.1,(abs_le.mp fBound).1])
      (by linarith only [bRange.2,(abs_le.mp fBound).2])
  · rw [max_eq_right above,min_eq_left (by linarith : a-e+f ≤ b+f)]
    rw [show b-(b-a+e)+f = a-e+f by ring]
    exact clip_eq_of_unit _ (by linarith only [aRange.1,(abs_le.mp eBound).2,(abs_le.mp fBound).1])
      (by linarith only [aRange.2,(abs_le.mp eBound).1,(abs_le.mp fBound).2])

def maximumGates (left right next : Nat) : List AffineGate :=
  [⟨left,right,⟨1,1⟩,⟨-1,1⟩,⟨0,1⟩⟩,⟨right,next,⟨1,1⟩,⟨1,1⟩,⟨0,1⟩⟩]

def minimumGates (left right next : Nat) : List AffineGate :=
  [⟨right,left,⟨1,1⟩,⟨-1,1⟩,⟨0,1⟩⟩,⟨right,next,⟨1,1⟩,⟨-1,1⟩,⟨0,1⟩⟩]

def bitProductGate (operand bitWire : Nat) : AffineGate :=
  ⟨operand,bitWire,⟨1,1⟩,⟨2,1⟩,⟨-2,1⟩⟩

theorem bitProductGate_value (operand bitWire : Nat) (x : Nat → Rat) (flag : Bool) (offset : Rat)
    (range : 1/8 ≤ x operand ∧ x operand ≤ 7/8) (value : x bitWire = bit flag)
    (small : |offset| ≤ 1/32) :
    clip ((bitProductGate operand bitWire).value x offset) =
      if flag then x operand+offset else 0 := by
  change clip ((⟨1,1⟩ : Rational).toRat*x operand + (⟨2,1⟩ : Rational).toRat*x bitWire +
    (⟨-2,1⟩ : Rational).toRat+offset) = _
  rw [value,show (⟨1,1⟩ : Rational).toRat = (1 : Rat) by norm_num [Rational.toRat_eq_div],
    show (⟨2,1⟩ : Rational).toRat = (2 : Rat) by norm_num [Rational.toRat_eq_div],
    show (⟨-2,1⟩ : Rational).toRat = -(2 : Rat) by norm_num [Rational.toRat_eq_div],one_mul]
  cases flag
  · simp only [bit,Bool.false_eq_true,↓reduceIte,mul_zero,add_zero]
    unfold clip
    have h : x operand + -2 + offset ≤ 0 := by linarith only [range.2,(abs_le.mp small).2]
    exact max_eq_left ((min_le_right ..).trans h)
  · simp only [bit,↓reduceIte,mul_one]
    rw [show x operand+2+(-2)+offset = x operand+offset by ring]
    exact clip_eq_of_unit _ (by linarith only [range.1,(abs_le.mp small).1])
      (by linarith only [range.2,(abs_le.mp small).2])

end TFNP.QuadraticKKT.Backpropagation
