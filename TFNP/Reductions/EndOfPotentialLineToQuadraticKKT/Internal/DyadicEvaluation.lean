import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockEvaluation

/-! # Perturbation errors in the dyadic Horner circuit -/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

theorem dyadicGates_length (operand : Nat) (wires : List Nat) (accumulator base : Nat) :
    (dyadicGates operand wires accumulator base).length = 3*wires.length := by
  induction wires generalizing accumulator base with
  | nil => rfl
  | cons wire rest ih =>
    simp only [dyadicGates,List.length_append,ih,List.length_cons]
    change 3+3*rest.length = 3*(rest.length+1)
    omega

noncomputable def dyadicError (offset : Nat → Rat) : Bits → Nat → Rat → Rat
  | [], _, error => error
  | flag :: flags, base, error =>
    dyadicError offset flags (base+3) (digitError flag (offset base) (offset (base+1)) (offset (base+2)) error)

theorem dyadicError_abs_le (offset : Nat → Rat) (flags : Bits) (base : Nat) (error noise : Rat)
    (bounded : ∀ k, |offset k| ≤ noise) (initial : |error| ≤ 4*noise) :
    |dyadicError offset flags base error| ≤ 4*noise := by
  induction flags generalizing base error with
  | nil => exact initial
  | cons flag rest ih =>
    exact ih _ _ (digitError_abs_le flag _ _ _ _ noise (bounded base) (bounded (base+1)) (bounded (base+2)) initial)

private theorem digitGates_evaluated (v offset : Nat → Rat) (operand wire accumulator base : Nat)
    (flag : Bool) (previous error noise : Rat)
    (operandRange : 3/16 ≤ v operand ∧ v operand ≤ 9/16)
    (prevRange : 0 ≤ previous ∧ previous ≤ 1)
    (acc : v accumulator = 1/4+(v operand-1/4)*previous+error)
    (wireBit : v wire = bit flag)
    (steps : GateEquations v offset base (digitGates operand wire accumulator base))
    (bounded : ∀ k, |offset k| ≤ noise) (noiseSmall : noise ≤ 1/64) (errorBound : |error| ≤ 4*noise) :
    v (base+2) = 1/4+(v operand-1/4)*((previous+bit flag)/2)+
      digitError flag (offset base) (offset (base+1)) (offset (base+2)) error := by
  have first := steps.head
  have second := steps.tail.head
  have third := steps.tail.tail.head
  have a : v base = if flag then v operand+offset base else 0 := by
    rw [first]
    exact bitProductGate_value operand wire v flag (offset base)
      ⟨by linarith only [operandRange.1],by linarith only [operandRange.2]⟩ wireBit
      ((bounded base).trans (by linarith only [noiseSmall]))
  have b : v (base+1) =
      clip ((if flag then v operand+offset base else 0)-bit flag/4+1/4+offset (base+1)) := by
    rw [second]
    change clip ((⟨1,1⟩ : Rational).toRat*v base+(⟨-1,4⟩ : Rational).toRat*v wire+
      (⟨1,4⟩ : Rational).toRat+offset (base+1)) = _
    rw [a,wireBit]
    norm_num [Rational.toRat_eq_div]
    congr 1
    ring
  have c : v (base+2) = clip ((v accumulator+v (base+1))/2+offset (base+2)) := by
    rw [show base+2 = base+1+1 by omega,third]
    change clip ((⟨1,2⟩ : Rational).toRat*v accumulator+(⟨1,2⟩ : Rational).toRat*v (base+1)+
      (⟨0,1⟩ : Rational).toRat+offset (base+2)) = _
    norm_num [Rational.toRat_eq_div]
    congr 1
    ring
  rw [c,acc,b]
  exact digit_value (v operand) flag (1/4+(v operand-1/4)*previous) previous
    (offset base) (offset (base+1)) (offset (base+2)) noise operandRange.1 operandRange.2 rfl prevRange.1 prevRange.2
    noiseSmall (bounded base) (bounded (base+1)) (bounded (base+2)) error errorBound

/-- The emitted Horner circuit evaluates the exact ideal coefficient
plus a scalar depending only on its Boolean digits and gate offsets. -/
theorem dyadicGates_evaluated (v offset : Nat → Rat) (operand : Nat) (wires : List Nat) (flags : Bits)
    (base : Nat) (basePos : 0 < base) (previous error noise : Rat)
    (operandRange : 3/16 ≤ v operand ∧ v operand ≤ 9/16)
    (prevRange : 0 ≤ previous ∧ previous ≤ 1)
    (acc : v (base-1) = 1/4+(v operand-1/4)*previous+error)
    (bits : wires.map v = flags.map bit)
    (steps : GateEquations v offset base (dyadicGates operand wires (base-1) base))
    (bounded : ∀ k, |offset k| ≤ noise) (noiseSmall : noise ≤ 1/64) (errorBound : |error| ≤ 4*noise) :
    v (base+3*wires.length-1) = 1/4+(v operand-1/4)*digitFraction flags previous+
      dyadicError offset flags base error := by
  induction wires generalizing flags base previous error with
  | nil =>
    have length := congrArg List.length bits
    have empty : flags = [] := List.length_eq_zero_iff.mp (by simpa using length.symm)
    simpa only [empty,List.length_nil,Nat.mul_zero,Nat.add_zero,digitFraction,List.foldl_nil,dyadicError] using acc
  | cons wire rest ih =>
    cases flags with
    | nil => simp at bits
    | cons flag flags =>
      have ⟨wireEq,tailBits⟩ := List.cons.inj bits
      have ⟨digitSteps,tailSteps⟩ := steps.split
      let next := (previous+bit flag)/2
      let nextError := digitError flag (offset base) (offset (base+1)) (offset (base+2)) error
      have nextRange : 0 ≤ next ∧ next ≤ 1 := by
        cases flag <;> simp only [next,bit,Bool.false_eq_true,↓reduceIte] <;>
          constructor <;> linarith only [prevRange.1,prevRange.2]
      have nextBound : |nextError| ≤ 4*noise :=
        digitError_abs_le flag _ _ _ _ noise (bounded base) (bounded (base+1)) (bounded (base+2)) errorBound
      have nextAcc := digitGates_evaluated v offset operand wire (base-1) base flag previous error noise
        operandRange prevRange acc wireEq digitSteps bounded noiseSmall errorBound
      have accIndex : base+3-1 = base+2 := by omega
      have more : GateEquations v offset (base+3) (dyadicGates operand rest (base+3-1) (base+3)) := by
        rwa [accIndex]
      have finish := ih flags (base+3) (by omega) next nextError nextRange (by rwa [accIndex]) tailBits more nextBound
      rw [show base+3*(wire::rest).length-1 = base+3+3*rest.length-1 by simp only [List.length_cons]; omega,
        digitFraction_cons,dyadicError]
      exact finish

end TFNP.QuadraticKKT.Backpropagation
