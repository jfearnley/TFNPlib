import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedArithmetic
import TFNP.Data.Circuit.Unsigned

/-!
# Multiplying a coordinate by a dyadic coefficient

The bit product is exact on a zero bit. On a one bit it has the
correct slope plus the corresponding gate perturbation. A Horner
step combines it with the previous accumulator. The accumulated
error is independent of the coordinate when the bits are fixed.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

def digitGates (operand bitWire accumulator next : Nat) : List AffineGate :=
  [bitProductGate operand bitWire,
   ⟨next,bitWire,⟨1,1⟩,⟨-1,4⟩,⟨1,4⟩⟩,
   ⟨accumulator,next+1,⟨1,2⟩,⟨1,2⟩,⟨0,1⟩⟩]

def dyadicGates (operand : Nat) : List Nat → Nat → Nat → List AffineGate
  | [], _, _ => []
  | wire :: rest, accumulator, next =>
    digitGates operand wire accumulator next ++ dyadicGates operand rest (next+2) (next+3)

noncomputable def bitOffset (flag : Bool) (first correction : Rat) : Rat :=
  (if flag then first else 0)+correction

noncomputable def digitError (flag : Bool) (first correction last error : Rat) : Rat :=
  (error+bitOffset flag first correction)/2+last

noncomputable def digitFraction (flags : Bits) (start : Rat) : Rat :=
  flags.foldl (fun before flag => (before+bit flag)/2) start

theorem digitFraction_cons (flags : Bits) (start : Rat) (flag : Bool) :
    digitFraction (flag::flags) start = digitFraction flags ((start+bit flag)/2) := rfl

theorem digitFraction_in_unit (flags : Bits) (start : Rat) (lo : 0 ≤ start) (hi : start ≤ 1) :
    0 ≤ digitFraction flags start ∧ digitFraction flags start ≤ 1 := by
  induction flags generalizing start with
  | nil => exact ⟨lo,hi⟩
  | cons b bs ih =>
    rw [digitFraction_cons]
    cases b <;> simp only [bit,Bool.false_eq_true,↓reduceIte] <;>
      exact ih _ (by linarith only [lo]) (by linarith only [hi])

theorem digitFraction_unsigned (flags : Bits) (start : Rat) :
    digitFraction flags start =
      ((LocalOpt.unsigned flags.reverse : Rat)+start)/(2 : Rat)^flags.length := by
  induction flags generalizing start with
  | nil => simp [digitFraction,LocalOpt.unsigned]
  | cons flag rest ih =>
    rw [digitFraction_cons,ih,List.reverse_cons,LocalOpt.unsigned_append,List.length_cons,pow_succ]
    have single (flag : Bool) : LocalOpt.unsigned [flag] = if flag then 1 else 0 := by cases flag <;> rfl
    rw [single]
    cases flag <;> simp [bit] <;> ring

theorem digitError_abs_le (flag : Bool) (first correction last error noise : Rat)
    (firstBound : |first| ≤ noise) (correctionBound : |correction| ≤ noise)
    (lastBound : |last| ≤ noise) (errorBound : |error| ≤ 4*noise) :
    |digitError flag first correction last error| ≤ 4*noise := by
  have noiseNonneg : 0 ≤ noise := (abs_nonneg _).trans firstBound
  have selected : |if flag then first else 0| ≤ noise := by cases flag <;> simp_all
  unfold digitError bitOffset
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos (by norm_num : (0 : Rat) < 2)]
  have sum := abs_add_le error ((if flag then first else 0)+correction)
  have pair := abs_add_le (if flag then first else 0) correction
  linarith only [sum,pair,selected,correctionBound,lastBound,errorBound,noiseNonneg]

private theorem clipping_identity (a : Rat) (lo : 0 ≤ a) (hi : a ≤ 1) : clip a = a := by
  rw [clip,min_eq_right hi,max_eq_right lo]

/-- A Horner step preserves the intended affine dependence on the
operand. The returned error is a function of the bit and the gate
perturbations alone. -/
theorem digit_value (operand : Rat) (flag : Bool) (state previous first correction last noise : Rat)
    (operandLo : 3/16 ≤ operand) (operandHi : operand ≤ 9/16)
    (stateEq : state = 1/4+(operand-1/4)*previous)
    (prevLo : 0 ≤ previous) (prevHi : previous ≤ 1)
    (noiseSmall : noise ≤ 1/64)
    (firstBound : |first| ≤ noise) (correctionBound : |correction| ≤ noise)
    (lastBound : |last| ≤ noise) (err : Rat) (errBound : |err| ≤ 4*noise) :
    let bitProduct := if flag then operand+first else 0
    let adjusted := clip (bitProduct - bit flag/4 + 1/4 + correction)
    clip (((state+err)+adjusted)/2+last) =
      1/4+(operand-1/4)*((previous+bit flag)/2)+digitError flag first correction last err := by
  have eq : state = (1-previous)/4+operand*previous := by rw [stateEq]; ring
  have stateLo : 3/16 ≤ state := by
    rw [eq]
    have h := mul_le_mul_of_nonneg_right operandLo prevLo
    linarith only [h,prevHi]
  have stateHi : state ≤ 9/16 := by
    rw [eq]
    have h := mul_le_mul_of_nonneg_right operandHi prevLo
    linarith only [h,prevHi]
  obtain ⟨eLo,eHi⟩ := abs_le.mp errBound
  obtain ⟨fLo,fHi⟩ := abs_le.mp firstBound
  obtain ⟨cLo,cHi⟩ := abs_le.mp correctionBound
  obtain ⟨lLo,lHi⟩ := abs_le.mp lastBound
  cases flag
  · simp only [bit,digitError,bitOffset,Bool.false_eq_true,↓reduceIte,zero_add,zero_div,sub_zero,add_zero]
    rw [clipping_identity (1/4+correction) (by linarith only [cLo,noiseSmall]) (by linarith only [cHi,noiseSmall])]
    rw [clipping_identity _ (by linarith only [stateLo,eLo,cLo,lLo,noiseSmall])
        (by linarith only [stateHi,eHi,cHi,lHi,noiseSmall]),stateEq]
    ring
  · simp only [bit,digitError,bitOffset,↓reduceIte]
    rw [clipping_identity (operand+first-1/4+1/4+correction) (by linarith only [operandLo,fLo,cLo,noiseSmall])
        (by linarith only [operandHi,fHi,cHi,noiseSmall])]
    rw [clipping_identity _ (by linarith only [stateLo,operandLo,eLo,fLo,cLo,lLo,noiseSmall])
        (by linarith only [stateHi,operandHi,eHi,fHi,cHi,lHi,noiseSmall]),stateEq]
    ring

end TFNP.QuadraticKKT.Backpropagation
