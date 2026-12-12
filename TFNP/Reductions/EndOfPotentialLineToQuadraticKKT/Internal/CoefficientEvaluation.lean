import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.DyadicEvaluation

/-! # Read a signed dyadic coefficient as an affine function -/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

theorem coefficientBlock_next (operand : Nat) (coordinate : Option Nat) (wires : List Nat) (base : Nat) :
    (coefficientBlock operand coordinate wires base).next =
      base+(coefficientBlock operand coordinate wires base).gates.length := by
  simp only [coefficientBlock,List.length_cons,List.length_append,List.length_nil]
  omega

theorem coefficientBlock_output (operand : Nat) (coordinate : Option Nat) (wires : List Nat) (base : Nat) :
    (coefficientBlock operand coordinate wires base).output = base+1+3*wires.length := by
  simp only [coefficientBlock,dyadicGates_length]

noncomputable def coefficientFraction (flags : Bits) : Rat :=
  digitFraction flags 0

noncomputable def coefficientError (offset : Nat → Rat) (railError : Rat) (flags : Bits) (base : Nat) : Rat :=
  railError*coefficientFraction flags+dyadicError offset flags (base+1) (offset base)+offset (base+1+3*flags.length)

theorem coefficientError_abs_le (offset : Nat → Rat) (railError noise : Rat) (flags : Bits) (base : Nat)
    (railBound : |railError| ≤ noise) (bounded : ∀ k, |offset k| ≤ noise) :
    |coefficientError offset railError flags base| ≤ 6*noise := by
  have nonneg := (abs_nonneg _).trans railBound
  have fraction : 0 ≤ coefficientFraction flags ∧ coefficientFraction flags ≤ 1 :=
    digitFraction_in_unit flags 0 le_rfl zero_le_one
  have dyadic := dyadicError_abs_le offset flags (base+1) (offset base) noise bounded
    ((bounded base).trans (by linarith only [nonneg]))
  have rail : |railError*coefficientFraction flags| ≤ noise := by
    rw [abs_mul,abs_of_nonneg fraction.1]
    exact (mul_le_mul_of_nonneg_left fraction.2 (abs_nonneg railError)).trans_eq (mul_one _) |>.trans railBound
  unfold coefficientError
  have sum := abs_add_le (railError*coefficientFraction flags) (dyadicError offset flags (base+1) (offset base))
  have last := abs_add_le (railError*coefficientFraction flags+dyadicError offset flags (base+1) (offset base))
    (offset (base+1+3*flags.length))
  linarith only [rail,dyadic,sum,last,bounded (base+1+3*flags.length)]

theorem coefficientBlock_evaluated (v offset : Nat → Rat) (operand : Nat) (coordinate : Option Nat)
    (wires : List Nat) (flags : Bits) (base : Nat) (railError noise : Rat)
    (xyRange : 0 ≤ coordinate.elim 1 v ∧ coordinate.elim 1 v ≤ 1)
    (rail : v operand = 1/4+(coordinate.elim 1 v)/4+railError)
    (railBound : |railError| ≤ noise) (bits : wires.map v = flags.map bit)
    (bounded : ∀ k, |offset k| ≤ noise) (noiseSmall : noise ≤ 1/64)
    (steps : GateEquations v offset base (coefficientBlock operand coordinate wires base).gates) :
    v (coefficientBlock operand coordinate wires base).output =
      1/2+(coordinate.elim 1 v)*(coefficientFraction flags-1/2)/4+coefficientError offset railError flags base := by
  let u := coordinate.elim 1 v
  let last := base+1+3*wires.length
  let d := dyadicGates operand wires base (base+1)
  let finish : AffineGate := coordinate.elim (scaleGate (last-1) Rational.one ⟨1,8⟩)
    (fun j => ⟨last-1,j,⟨1,1⟩,⟨-1,8⟩,⟨1,4⟩⟩)
  have form : (coefficientBlock operand coordinate wires base).gates = constantGate ⟨1,4⟩ :: d++[finish] := by
    cases coordinate <;> simp only [coefficientBlock,dyadicGates_length,d,finish,last,Option.elim]
  have nonneg := (abs_nonneg _).trans railBound
  have init₀ := (abs_le.mp (bounded base)).1
  have init₁ := (abs_le.mp (bounded base)).2
  have ⟨railLo,railHi⟩ := abs_le.mp railBound
  have opRange : 3/16 ≤ v operand ∧ v operand ≤ 9/16 := by
    change v operand = 1/4+u/4+railError at rail
    constructor <;> linarith only [rail,xyRange.1,xyRange.2,railLo,railHi,noiseSmall]
  rw [form] at steps
  have head := steps.head
  rw [constantGate_value] at head
  have quarter : (⟨1,4⟩ : Rational).toRat = 1/4 := by norm_num [Rational.toRat_eq_div]
  rw [quarter,clip,min_eq_right (by linarith only [init₁,noiseSmall]),
    max_eq_right (by linarith only [init₀,noiseSmall])] at head
  have ⟨digits,final⟩ := steps.tail.split
  have accumulator : v (base+1-1) = 1/4+(v operand-1/4)*0+offset base := by
    simpa only [Nat.add_sub_cancel,mul_zero,add_zero] using head
  have digits' : GateEquations v offset (base+1) (dyadicGates operand wires (base+1-1) (base+1)) := by
    simpa only [Nat.add_sub_cancel] using digits
  have acc := dyadicGates_evaluated v offset operand wires flags (base+1) (by omega) 0 (offset base) noise opRange
    ⟨le_rfl,zero_le_one⟩ accumulator bits digits' bounded noiseSmall ((bounded base).trans (by linarith only [nonneg]))
  have lengths : flags.length = wires.length := by
    have h := congrArg List.length bits
    simpa only [List.length_map] using h.symm
  have term := final.head
  change v (base+1+d.length) = clip (finish.value v (offset (base+1+d.length))) at term
  rw [show base+1+d.length = last by simp only [d,dyadicGates_length,last]] at term
  let e := coefficientError offset railError flags base
  let f := coefficientFraction flags
  have eBound : -(6*noise) ≤ e ∧ e ≤ 6*noise :=
    abs_le.mp (coefficientError_abs_le offset railError noise flags base railBound bounded)
  have fRange : 0 ≤ f ∧ f ≤ 1 := digitFraction_in_unit flags 0 le_rfl zero_le_one
  have uRange : 0 ≤ u ∧ u ≤ 1 := xyRange
  have mulLow := mul_le_mul_of_nonneg_left (show (-(1/2) : Rat) ≤ f-1/2 by linarith only [fRange.1]) uRange.1
  have mulHigh := mul_le_mul_of_nonneg_left (show f-1/2 ≤ (1/2 : Rat) by linarith only [fRange.2]) uRange.1
  have exactValue : finish.value v (offset last) = 1/2+u*(f-1/2)/4+e := by
    change v (last-1) = 1/4+(v operand-1/4)*f+dyadicError offset flags (base+1) (offset base) at acc
    have h : e = railError*f+dyadicError offset flags (base+1) (offset base)+offset last := by
      simp only [e,coefficientError,f,last,lengths]
    rw [h]
    cases coordinate with
    | none =>
      simp only [finish,scaleGate_value,Rational.toRat_one,one_mul,acc,rail,u,Option.elim]
      norm_num [Rational.toRat_eq_div]
      ring
    | some j =>
      change (⟨1,1⟩ : Rational).toRat*v (last-1)+(⟨-1,8⟩ : Rational).toRat*v j+
        (⟨1,4⟩ : Rational).toRat+offset last = _
      rw [acc,rail]
      norm_num [Rational.toRat_eq_div,u,Option.elim]
      ring
  rw [coefficientBlock_output]
  change v last = 1/2+u*(f-1/2)/4+e
  rw [term,exactValue,clip,min_eq_right _,max_eq_right _]
  · nlinarith only [mulLow,uRange.2,eBound.1,noiseSmall]
  · nlinarith only [mulHigh,uRange.2,eBound.2,noiseSmall]

end TFNP.QuadraticKKT.Backpropagation
