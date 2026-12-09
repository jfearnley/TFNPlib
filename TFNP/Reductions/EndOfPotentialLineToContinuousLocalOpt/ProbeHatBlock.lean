import TFNP.Data.Circuit.RationalTrace.Blocks
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridInterpolation

/-! # Arithmetic gates for the three interpolation weights of one axis -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def hatGates (base zeroPin one coordinate address : Nat) : List Gate :=
  [.sub coordinate address,.sub zeroPin base,.max base (base+1),.sub one (base+2),.max zeroPin (base+3)]

private theorem hatGates_valid (ports base zeroPin one coordinate address : Nat)
    (zeroReady : zeroPin < base) (oneReady : one < base) (coordReady : coordinate < base) (addressReady : address < base) :
    validGates ports base (hatGates base zeroPin one coordinate address) = true := by
  simp only [hatGates,validGates,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.and_true]
  omega

private theorem hatGates_evaluated {ports values : Nat → ℚ} (base zeroPin one coordinate address : Nat)
    (zeroVal : values zeroPin = 0) (oneVal : values one = 1)
    (steps : Evaluated ports values base (hatGates base zeroPin one coordinate address)) :
    values (base+4) = gridHat (values coordinate-values address) := by
  have diff : values base = values coordinate-values address := steps 0 (by change 0 < 5; decide)
  have reverse : values (base+1) = values zeroPin-values base := steps 1 (by change 1 < 5; decide)
  have absolute : values (base+2) = max (values base) (values (base+1)) := steps 2 (by change 2 < 5; decide)
  have subtract : values (base+3) = values one-values (base+2) := steps 3 (by change 3 < 5; decide)
  have output : values (base+4) = max (values zeroPin) (values (base+3)) := steps 4 (by change 4 < 5; decide)
  rw [output,subtract,absolute,reverse,diff,zeroVal,oneVal,zero_sub,gridHat]
  rfl

structure StencilPins where
  left : Nat
  center : Nat
  right : Nat

def StencilPins.Before (pins : StencilPins) (base : Nat) : Prop :=
  pins.left < base ∧ pins.center < base ∧ pins.right < base

def hatPins (base : Nat) : StencilPins := ⟨base+6,base+11,base+16⟩

def axisHatGates (base zeroPin one coordinate address : Nat) : List Gate :=
  [.sub address one,.add address one] ++
    (hatGates (base+2) zeroPin one coordinate base ++
      (hatGates (base+7) zeroPin one coordinate address ++ hatGates (base+12) zeroPin one coordinate (base+1)))

@[simp] theorem axisHatGates_length (base zeroPin one coordinate address : Nat) :
    (axisHatGates base zeroPin one coordinate address).length = 17 := rfl

theorem hatPins_before (base : Nat) : (hatPins base).Before (base+17) := by
  change base+6 < base+17 ∧ base+11 < base+17 ∧ base+16 < base+17
  omega

theorem axisHatGates_valid (ports base zeroPin one coordinate address : Nat)
    (zeroReady : zeroPin < base) (oneReady : one < base) (coordReady : coordinate < base) (addressReady : address < base) :
    validGates ports base (axisHatGates base zeroPin one coordinate address) = true := by
  have offsets : validGates ports base [.sub address one,.add address one] = true := by
    simp only [validGates,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.and_true]
    omega
  have left := hatGates_valid ports (base+2) zeroPin one coordinate base (by omega) (by omega) (by omega) (by omega)
  have middle := hatGates_valid ports (base+7) zeroPin one coordinate address (by omega) (by omega) (by omega) (by omega)
  have right := hatGates_valid ports (base+12) zeroPin one coordinate (base+1) (by omega) (by omega) (by omega) (by omega)
  unfold axisHatGates
  rw [validGates_append,offsets]
  change (_ && validGates ports (base+2) _) = true
  rw [validGates_append,left]
  change (_ && (_ && validGates ports (base+7) _)) = true
  rw [validGates_append,middle]
  change (_ && (_ && (_ && validGates ports (base+12) _))) = true
  rw [right]
  rfl

theorem axisHatGates_evaluated {ports values : Nat → ℚ} (base zeroPin one coordinate address : Nat)
    (zeroVal : values zeroPin = 0) (oneVal : values one = 1)
    (steps : Evaluated ports values base (axisHatGates base zeroPin one coordinate address)) :
    values (hatPins base).left = gridHat (values coordinate-(values address-1)) ∧
    values (hatPins base).center = gridHat (values coordinate-values address) ∧
    values (hatPins base).right = gridHat (values coordinate-(values address+1)) := by
  unfold axisHatGates at steps
  obtain ⟨offsets,tails⟩ := steps.append
  obtain ⟨left,inner⟩ := tails.append
  obtain ⟨middle,right⟩ := inner.append
  have lower : values base = values address-values one := offsets 0 (by change 0 < 2; decide)
  have upper : values (base+1) = values address+values one := offsets 1 (by change 1 < 2; decide)
  have a := hatGates_evaluated (base+2) zeroPin one coordinate base zeroVal oneVal left
  have b := hatGates_evaluated (base+7) zeroPin one coordinate address zeroVal oneVal middle
  have c := hatGates_evaluated (base+12) zeroPin one coordinate (base+1) zeroVal oneVal right
  rw [lower,oneVal] at a
  rw [upper,oneVal] at c
  exact ⟨a,b,c⟩

end TFNP.MeteredSubdivision
