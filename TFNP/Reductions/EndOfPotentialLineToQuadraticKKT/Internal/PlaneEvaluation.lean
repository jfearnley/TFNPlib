import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockReadiness

/-! # The affine pieces represented by the coefficient circuits -/

namespace TFNP.QuadraticKKT.Backpropagation

noncomputable def planeError (offset : Nat → Rat) (rails : Rat × Rat × Rat)
    (digits : Bits × Bits × Bits) (base : Nat) : Rat :=
  let xStart := base+2+3*digits.1.length
  let yStart := xStart+2+3*digits.2.1.length
  let finish := yStart+2+3*digits.2.2.length
  coefficientError offset rails.1 digits.1 base+
    coefficientError offset rails.2.1 digits.2.1 xStart+
    coefficientError offset rails.2.2 digits.2.2 yStart+offset finish+offset (finish+1)

theorem planeError_abs_le (offset : Nat → Rat) (rails : Rat × Rat × Rat) (digits : Bits × Bits × Bits)
    (base : Nat) (noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise)
    (railBounds : |rails.1| ≤ noise ∧ |rails.2.1| ≤ noise ∧ |rails.2.2| ≤ noise) :
    |planeError offset rails digits base| ≤ 20*noise := by
  let xStart := base+2+3*digits.1.length
  let yStart := xStart+2+3*digits.2.1.length
  let finish := yStart+2+3*digits.2.2.length
  let e := coefficientError offset rails.1 digits.1 base
  let dx := coefficientError offset rails.2.1 digits.2.1 xStart
  let dy := coefficientError offset rails.2.2 digits.2.2 yStart
  change |e+dx+dy+offset finish+offset (finish+1)| ≤ _
  have eBound := coefficientError_abs_le offset rails.1 noise digits.1 base railBounds.1 bounded
  have dxBound := coefficientError_abs_le offset rails.2.1 noise digits.2.1 xStart railBounds.2.1 bounded
  have dyBound := coefficientError_abs_le offset rails.2.2 noise digits.2.2 yStart railBounds.2.2 bounded
  linarith only [eBound,dxBound,dyBound,bounded finish,bounded (finish+1),abs_add_le e dx,
    abs_add_le (e+dx) dy,abs_add_le (e+dx+dy) (offset finish),
    abs_add_le (e+dx+dy+offset finish) (offset (finish+1))]

noncomputable def planeValue (x y : Rat) (digits : Bits × Bits × Bits) : Rat :=
  1/2+((coefficientFraction digits.1-1/2)+x*(coefficientFraction digits.2.1-1/2)+
    y*(coefficientFraction digits.2.2-1/2))/4

private theorem scaledCoefficient_abs_le (coordinate fraction : Rat)
    (coord : 0 ≤ coordinate ∧ coordinate ≤ 1) (approx : |fraction-1/2| ≤ 1/8) :
    |coordinate*(fraction-1/2)/4| ≤ 1/32 := by
  rw [abs_div,abs_of_pos (by norm_num : (0 : Rat) < 4),abs_mul,abs_of_nonneg coord.1]
  have h := mul_le_mul coord.2 approx (abs_nonneg _) zero_le_one
  linarith only [h]

/-- An encoded plane whose coefficients fit the smaller signed range
has no clipping in its final additions. Its perturbation is a scalar
depending only on the address bits and the fixed offsets. -/
theorem planeBlock_evaluated (v offset : Nat → Rat) (base : Nat) (operands : Nat × Nat × Nat)
    (width : Nat) (wires : List Nat) (digits : Bits × Bits × Bits)
    (rails : Rat × Rat × Rat) (noise : Rat)
    (xBox : 0 ≤ v 0 ∧ v 0 ≤ 1) (yBox : 0 ≤ v 1 ∧ v 1 ≤ 1)
    (railValues : v operands.1 = 1/2+rails.1 ∧ v operands.2.1 = 1/4+v 0/4+rails.2.1 ∧
      v operands.2.2 = 1/4+v 1/4+rails.2.2)
    (railBounds : |rails.1| ≤ noise ∧ |rails.2.1| ≤ noise ∧ |rails.2.2| ≤ noise)
    (readDigits : (wires.take width).reverse.map v = digits.1.map BooleanArithmetic.bit ∧
      ((wires.drop width).take width).reverse.map v = digits.2.1.map BooleanArithmetic.bit ∧
      ((wires.drop (2*width)).take width).reverse.map v = digits.2.2.map BooleanArithmetic.bit)
    (signed : |coefficientFraction digits.1-1/2| ≤ 1/8 ∧
      |coefficientFraction digits.2.1-1/2| ≤ 1/8 ∧ |coefficientFraction digits.2.2-1/2| ≤ 1/8)
    (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset base (planeBlock base operands width wires).gates) :
    v (planeBlock base operands width wires).output =
      planeValue (v 0) (v 1) digits+planeError offset rails digits base := by
  let wa := (wires.take width).reverse
  let wx := ((wires.drop width).take width).reverse
  let wy := ((wires.drop (2*width)).take width).reverse
  let fixed := coefficientBlock operands.1 none wa base
  let alongX := coefficientBlock operands.2.1 (some 0) wx fixed.next
  let alongY := coefficientBlock operands.2.2 (some 1) wy alongX.next
  let add := fun a b => AffineGate.mk a b Rational.one Rational.one ⟨-1,2⟩
  change GateEquations v offset base
    (fixed.gates++alongX.gates++alongY.gates++[add fixed.output alongX.output,add alongY.next alongY.output]) at steps
  rw [List.append_assoc,List.append_assoc] at steps
  obtain ⟨aSteps,others⟩ := steps.split
  have xStart : fixed.next = base+fixed.gates.length := coefficientBlock_next ..
  rw [← xStart] at others
  obtain ⟨xSteps,later⟩ := others.split
  have yStart : alongX.next = fixed.next+alongX.gates.length := coefficientBlock_next ..
  rw [← yStart] at later
  obtain ⟨ySteps,finish⟩ := later.split
  have finishIndex : alongY.next = alongX.next+alongY.gates.length := coefficientBlock_next ..
  rw [← finishIndex] at finish
  have less : noise ≤ 1/64 := by linarith only [small]
  have aEq := coefficientBlock_evaluated v offset operands.1 none wa digits.1 base rails.1 noise
    ⟨zero_le_one,le_rfl⟩ (by norm_num; exact railValues.1) railBounds.1 readDigits.1 bounded less aSteps
  have xEq := coefficientBlock_evaluated v offset operands.2.1 (some 0) wx digits.2.1 fixed.next rails.2.1 noise
    xBox railValues.2.1 railBounds.2.1 readDigits.2.1 bounded less xSteps
  have yEq := coefficientBlock_evaluated v offset operands.2.2 (some 1) wy digits.2.2 alongX.next rails.2.2 noise
    yBox railValues.2.2 railBounds.2.2 readDigits.2.2 bounded less ySteps
  let az := (coefficientFraction digits.1-1/2)/4
  let xz := v 0*(coefficientFraction digits.2.1-1/2)/4
  let yz := v 1*(coefficientFraction digits.2.2-1/2)/4
  let ae := coefficientError offset rails.1 digits.1 base
  let xe := coefficientError offset rails.2.1 digits.2.1 fixed.next
  let ye := coefficientError offset rails.2.2 digits.2.2 alongX.next
  let off0 := offset alongY.next
  let off1 := offset (alongY.next+1)
  have a' : v fixed.output = 1/2+az+ae := by
    simpa only [fixed,Option.elim,one_mul,az,ae] using aEq
  have x' : v alongX.output = 1/2+xz+xe := xEq
  have y' : v alongY.output = 1/2+yz+ye := yEq
  have aBound : |az| ≤ 1/32 := by
    simpa only [one_mul] using scaledCoefficient_abs_le 1 (coefficientFraction digits.1) ⟨zero_le_one,le_rfl⟩ signed.1
  have xBound : |xz| ≤ 1/32 := scaledCoefficient_abs_le _ _ xBox signed.2.1
  have yBound : |yz| ≤ 1/32 := scaledCoefficient_abs_le _ _ yBox signed.2.2
  have aError : |ae| ≤ 6*noise := coefficientError_abs_le _ _ _ _ _ railBounds.1 bounded
  have xError : |xe| ≤ 6*noise := coefficientError_abs_le _ _ _ _ _ railBounds.2.1 bounded
  have yError : |ye| ≤ 6*noise := coefficientError_abs_le _ _ _ _ _ railBounds.2.2 bounded
  have firstBound : |off0| ≤ noise := bounded alongY.next
  have secondBound : |off1| ≤ noise := bounded (alongY.next+1)
  have add_value (i j : Nat) (off : Rat) : (add i j).value v off = v i+v j-1/2+off := by
    norm_num [add,AffineGate.value,AffineGate.linear,Rational.toRat_eq_div,Rational.one,sub_eq_add_neg]
  have first := finish.head
  have second := finish.tail.head
  rw [add_value,a',x'] at first
  have firstRange : 0 ≤ 1/2+az+ae+(1/2+xz+xe)-1/2+off0 ∧
      1/2+az+ae+(1/2+xz+xe)-1/2+off0 ≤ 1 := by
    constructor <;> linarith only [(abs_le.mp aBound).1,(abs_le.mp aBound).2,(abs_le.mp xBound).1,(abs_le.mp xBound).2,
      (abs_le.mp aError).1,(abs_le.mp aError).2,(abs_le.mp xError).1,(abs_le.mp xError).2,
      (abs_le.mp firstBound).1,(abs_le.mp firstBound).2,small]
  change v alongY.next = clip (1/2+az+ae+(1/2+xz+xe)-1/2+off0) at first
  rw [clip,min_eq_right firstRange.2,max_eq_right firstRange.1] at first
  have secondRange : 0 ≤ v alongY.next+v alongY.output-1/2+off1 ∧
      v alongY.next+v alongY.output-1/2+off1 ≤ 1 := by
    rw [first,y']
    constructor <;> linarith only [(abs_le.mp aBound).1,(abs_le.mp aBound).2,(abs_le.mp xBound).1,(abs_le.mp xBound).2,
      (abs_le.mp yBound).1,(abs_le.mp yBound).2,(abs_le.mp aError).1,(abs_le.mp aError).2,(abs_le.mp xError).1,
      (abs_le.mp xError).2,(abs_le.mp yError).1,(abs_le.mp yError).2,(abs_le.mp firstBound).1,(abs_le.mp firstBound).2,
      (abs_le.mp secondBound).1,(abs_le.mp secondBound).2,small]
  rw [add_value,clip,min_eq_right secondRange.2,max_eq_right secondRange.1,first,y'] at second
  have lengths (ws : List Nat) (bits : Bits) (eq : ws.map v = bits.map BooleanArithmetic.bit) :
      ws.length = bits.length := by simpa only [List.length_map] using congrArg List.length eq
  have nextIndex (j base : Nat) (coord : Option Nat) (ws : List Nat) (bits : Bits)
      (eq : ws.map v = bits.map BooleanArithmetic.bit) :
      (coefficientBlock j coord ws base).next = base+2+3*bits.length := by
    simp only [coefficientBlock,dyadicGates_length,lengths ws bits eq]
    omega
  have aEnd : fixed.next = base+2+3*digits.1.length := nextIndex _ _ _ _ _ readDigits.1
  have xEnd : alongX.next = fixed.next+2+3*digits.2.1.length := nextIndex _ _ _ _ _ readDigits.2.1
  have yEnd : alongY.next = alongX.next+2+3*digits.2.2.length := nextIndex _ _ _ _ _ readDigits.2.2
  have formula : planeError offset rails digits base = ae+xe+ye+off0+off1 := by
    simp only [planeError,ae,xe,ye,off0,off1,aEnd,xEnd,yEnd]
  change v (alongY.next+1) = _
  rw [second,formula]
  dsimp only [planeValue,az,xz,yz]
  ring

end TFNP.QuadraticKKT.Backpropagation
