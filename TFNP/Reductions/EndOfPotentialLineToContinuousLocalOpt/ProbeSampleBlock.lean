import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeInterpolationBlock

/-! # Decode a stencil color into its height and two velocity coordinates -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

structure ColorPins where
  high : Nat
  east : Nat
  west : Nat
  north : Nat
  south : Nat

def ColorPins.Before (pins : ColorPins) (base : Nat) : Prop :=
  pins.high < base ∧ pins.east < base ∧ pins.west < base ∧ pins.north < base ∧ pins.south < base

def colorPins (pins : List Nat) (sample : Nat) : ColorPins :=
  let atColor := 5*sample
  ⟨pins[atColor]?.getD 0,pins[atColor+1]?.getD 0,pins[atColor+2]?.getD 0,
    pins[atColor+3]?.getD 0,pins[atColor+4]?.getD 0⟩

def sampleGates (base total doubleSide two : Nat) (offset : ℤ) (pins : ColorPins) : List Gate :=
  [.constant ⟨offset,1⟩,.add total base,.sub doubleSide (base+1),.add (base+1) (base+1),
    .add two (base+3),.mul pins.high (base+4),.add (base+2) (base+5),
    .sub pins.east pins.west,.sub pins.north pins.south]

theorem sampleGates_valid (ports base total doubleSide two : Nat) (offset : ℤ) (pins : ColorPins)
    (totalReady : total < base) (sideReady : doubleSide < base) (twoReady : two < base) (ready : pins.Before base) :
    validGates ports base (sampleGates base total doubleSide two offset pins) = true := by
  obtain ⟨high,east,west,north,south⟩ := ready
  have constant : (⟨offset,1⟩ : Rational).valid = true :=
    (Rational.valid_iff _).mpr ⟨by change 0 < 1; decide,by simp⟩
  simp only [sampleGates,validGates,Gate.ready,constant,Bool.and_eq_true_iff,Bool.and_true,Bool.true_and,
    decide_eq_true_eq]
  omega

def colorFlag (color : StaircaseColor) (i : Nat) : ℚ :=
  if (colorBits color)[i]?.getD false then 1 else 0

def ColorPins.Reads (pins : ColorPins) (values : Nat → ℚ) (color : StaircaseColor) : Prop :=
  values pins.high = colorFlag color 0 ∧ values pins.east = colorFlag color 1 ∧
    values pins.west = colorFlag color 2 ∧ values pins.north = colorFlag color 3 ∧ values pins.south = colorFlag color 4

theorem sampleGates_evaluated {ports values : Nat → ℚ} (base total doubleSide two side : Nat)
    (offset : ℤ) (i j : ℤ) (pins : ColorPins) (color : StaircaseColor)
    (atSample : values total+(offset : ℚ) = (i : ℚ)+(j : ℚ))
    (sizeVal : values doubleSide = 2*(side : ℚ)) (twoVal : values two = 2) (read : pins.Reads values color)
    (steps : Evaluated ports values base (sampleGates base total doubleSide two offset pins)) :
    values (base+6) = color.height side (i,j) ∧
      values (base+7) = color.displacement.1 ∧ values (base+8) = color.displacement.2 := by
  have off : values base = (⟨offset,1⟩ : Rational).toRat := steps 0 (by change 0 < 9; decide)
  have literal : values base = (offset : ℚ) := by rw [off,Rational.toRat_eq_div]; simp
  have sum : values (base+1) = values total+values base := steps 1 (by change 1 < 9; decide)
  have low : values (base+2) = values doubleSide-values (base+1) := steps 2 (by change 2 < 9; decide)
  have twice : values (base+3) = values (base+1)+values (base+1) := steps 3 (by change 3 < 9; decide)
  have jump : values (base+4) = values two+values (base+3) := steps 4 (by change 4 < 9; decide)
  have jumpOn : values (base+5) = values pins.high*values (base+4) := steps 5 (by change 5 < 9; decide)
  have height : values (base+6) = values (base+2)+values (base+5) := steps 6 (by change 6 < 9; decide)
  have horizontal : values (base+7) = values pins.east-values pins.west := steps 7 (by change 7 < 9; decide)
  have vertical : values (base+8) = values pins.north-values pins.south := steps 8 (by change 8 < 9; decide)
  obtain ⟨high,east,west,north,south⟩ := read
  rw [height,jumpOn,jump,twice,low,sum,literal,atSample,sizeVal,twoVal,high,horizontal,east,west,vertical,north,south]
  cases color <;> norm_num [colorFlag,colorBits,StaircaseColor.height,StaircaseColor.displacement] <;> ring

end TFNP.MeteredSubdivision
