import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityProbes

/-! # Accuracy of the shifted input to a parity probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa

theorem probeInputGates_ready (input base count : Nat) (parity : Bool) (probe : Nat)
    (earlier : input < base) (countPos : 0 < count) :
    CircuitReady base (probeInputGates input base count parity probe) := by
  change (input < base ∧ 0 < base ∧ 0 < 2*count ∧ 0 < 1 ∧ 0 < (32*count)*(64*count)) ∧
    (base < base+1 ∧ 0 < base+1 ∧ 0 < 1 ∧ 0 < 1 ∧ 0 < 32*count) ∧ True
  exact ⟨⟨earlier,by omega,by positivity,by decide,by positivity⟩,
    ⟨by omega,by omega,by decide,by decide,by positivity⟩,trivial⟩

theorem probeInputGates_error (v offset : Nat → Rat) (input base count : Nat)
    (parity : Bool) (probe : Probe) (noise : Rat)
    (countPos : 0 < count) (inputRange : 0 ≤ v input ∧ v input ≤ 1)
    (steps : GateEquations v offset base (probeInputGates input base count parity probe.val))
    (firstBound : |offset base| ≤ noise) (secondBound : |offset (base+1)| ≤ noise) :
    |v (base+1)-shiftedAddress count parity probe (((2*count-1 : Nat) : Rat)*v input)/(2*(count : Rat))| ≤
      2*noise := by
  let n := (count : Rat)
  let cap := (2*n-1/16)/(2*n)
  let a := (((2*count-1 : Nat) : Rat)*v input+1-(parityBit parity : Rat)+probeShift probe)/(2*n)
  have nPos : 0 < n := by dsimp only [n]; exact_mod_cast countPos
  have nOne : 1 ≤ n := by dsimp only [n]; exact_mod_cast (Nat.succ_le_of_lt countPos)
  have capRange : 0 ≤ cap ∧ cap ≤ 1 := by
    refine ⟨div_nonneg (by linarith only [nOne]) (by positivity),?_⟩
    exact (div_le_one (by positivity)).mpr (by linarith only)
  have a0 : 0 ≤ a := by
    have prod := mul_nonneg (Nat.cast_nonneg (α := Rat) (2*count-1)) inputRange.1
    have p : (parityBit parity : Rat) ≤ 1 := by cases parity <;> norm_num [parityBit]
    apply div_nonneg _ (by positivity)
    linarith only [prod,p,(probeShift_range probe).1]
  let shift : Rational := ⟨32*(if parity then 0 else 1)+(probe.val+1),64*count⟩
  let edge : Rational := ⟨(32*count-1 : Nat),32*count⟩
  let span : Rational := ⟨(2*count-1 : Nat),2*count⟩
  have edgeEq : edge.toRat = cap := by
    simp only [edge,cap,n,Rational.toRat_eq_div,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ 32*count by omega),Nat.cast_one]
    field_simp
    push_cast
    ring
  have shiftEq : shift.toRat = (1-(parityBit parity : Rat)+probeShift probe)/(2*n) := by
    cases parity <;> simp only [shift,parityBit,probeShift,n,Bool.false_eq_true,↓reduceIte,
      Rational.toRat_eq_div,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] <;> field_simp <;> ring
  have spanEq : span.toRat*v input+shift.toRat = a := by
    rw [shiftEq]
    simp only [span,Rational.toRat_eq_div,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,a,n]
    ring
  have first := steps.head
  have second := steps.tail.head
  change v base = clip ((scaleGate input span.negate (edge.subRaw shift)).value v (offset base)) at first
  change v (base+1) = clip ((scaleGate base ⟨-1,1⟩ edge).value v (offset (base+1))) at second
  have minusOne : (⟨-1,1⟩ : Rational).toRat = -1 := by norm_num [Rational.toRat_eq_div]
  have edgeDen : 0 < edge.denominator := by dsimp only [edge]; positivity
  have shiftDen : 0 < shift.denominator := by dsimp only [shift]; positivity
  rw [scaleGate_value,Rational.negate_toRat,Rational.subRaw_toRat edgeDen shiftDen,edgeEq] at first
  rw [scaleGate_value,minusOne,edgeEq] at second
  have firstEq : v base = clip (cap-a+offset base) := by
    rw [first,← spanEq]
    congr 1
    ring
  have secondEq : v (base+1) = clip (cap-v base+offset (base+1)) := by
    rw [second]
    congr 1
    ring
  let clipped := clip (cap-a)
  have firstError : |v base-clipped| ≤ noise := by
    rw [firstEq]
    have error := clip_distance (cap-a+offset base) (cap-a)
    rw [show cap-a+offset base-(cap-a) = offset base by ring] at error
    exact error.trans firstBound
  have pureFirst : clipped = max 0 (cap-a) := by
    unfold clipped clip
    rw [min_eq_right (by linarith only [capRange.2,a0])]
  have ideal : clip (cap-clipped) = min cap a := by
    rw [pureFirst]
    rcases le_total a cap with below | above
    · rw [max_eq_right (sub_nonneg.mpr below),min_eq_right below,
        show cap-(cap-a) = a by ring]
      rw [clip,min_eq_right (below.trans capRange.2),max_eq_right a0]
    · rw [max_eq_left (sub_nonpos.mpr above),min_eq_left above,sub_zero,
        clip,min_eq_right capRange.2,max_eq_right capRange.1]
  have target : min cap a =
      shiftedAddress count parity probe (((2*count-1 : Nat) : Rat)*v input)/(2*n) := by
    have division : Monotone (fun z : Rat => z/(2*n)) :=
      fun _ _ h => div_le_div_of_nonneg_right h (by positivity)
    exact (Monotone.map_min division).symm
  rw [← target,← ideal,secondEq]
  apply (clip_distance _ _).trans
  rw [show cap-v base+offset (base+1)-(cap-clipped) =
      -(v base-clipped)+offset (base+1) by ring]
  have sum := abs_add_le (-(v base-clipped)) (offset (base+1))
  rw [abs_neg] at sum
  linarith only [sum,firstError,secondBound]

end TFNP.QuadraticKKT.Backpropagation
