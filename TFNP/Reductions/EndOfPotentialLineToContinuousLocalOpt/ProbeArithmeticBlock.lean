import TFNP.Data.Circuit.BooleanToArithmeticCorrect
import TFNP.Data.Circuit.RationalTrace.Plug
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeDecodeBlock
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeSampleBlock
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.SoftAddressBlock

/-! # Assemble one shifted probe from the address, query and stencil blocks -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

structure ProbeArithmeticInputs where
  rails : ProbeRails
  x : Nat
  y : Nat
  two : Nat
  doubleSide : Nat

structure ProbeArithmeticLayout where
  digitsX : Nat
  digitsY : Nat
  decodeX : Nat
  decodeY : Nat
  colorGateBase : Nat
  hatsX : Nat
  hatsY : Nat
  total : Nat
  samples : Nat
  height : Nat
  horizontal : Nat
  vertical : Nat

def probeArithmeticLayout (base width colorGateCount : Nat) : ProbeArithmeticLayout :=
  let digitsX := base+3
  let digitsY := digitsX+8*width
  let decodeX := digitsY+8*width
  let decodeY := decodeX+2*width
  let colorGateBase := decodeY+2*width
  let hatsX := colorGateBase+colorGateCount
  let hatsY := hatsX+17
  let total := hatsY+17
  let samples := total+1
  let height := samples+81
  ⟨digitsX,digitsY,decodeX,decodeY,colorGateBase,hatsX,hatsY,total,samples,height,height+20,height+40⟩

def probeArithmeticWidth (width colorGateCount : Nat) : Nat := 179+20*width+colorGateCount

def probeArithmeticOutputs (layout : ProbeArithmeticLayout) : StencilPins :=
  ⟨layout.height+19,layout.horizontal+19,layout.vertical+19⟩

def probeSamplesMatrix (base outputOffset : Nat) : StencilMatrix :=
  ⟨⟨base+outputOffset,base+9+outputOffset,base+18+outputOffset⟩,
   ⟨base+27+outputOffset,base+36+outputOffset,base+45+outputOffset⟩,
   ⟨base+54+outputOffset,base+63+outputOffset,base+72+outputOffset⟩⟩

def probeShift (index : Nat) : Rational := (⟨index,16⟩ : Rational).normalize

def probeOffsetAt (i : Nat) : ℤ × ℤ := probeOffsets[i]?.getD (0,0)

def probeSampleGates (base total doubleSide two : Nat) (pins : List Nat) : List Gate :=
  (List.range 9).flatMap fun i =>
    let shift := probeOffsetAt i
    sampleGates (base+9*i) total doubleSide two (shift.1+shift.2) (colorPins pins i)

def probeArithmeticGates (input : ProbeArithmeticInputs) (base index : Nat) (cuts : List Nat)
    (colorCircuit : Circuit) : List Gate :=
  let width := cuts.length
  let layout := probeArithmeticLayout base width colorCircuit.gates.length
  let xPins := probeDigitsPins layout.digitsX width
  let yPins := probeDigitsPins layout.digitsY width
  let xAddress := decodeAddressOutput layout.decodeX input.rails.zero width
  let yAddress := decodeAddressOutput layout.decodeY input.rails.zero width
  let colorPins := colorCircuit.outputsOn layout.colorGateBase
  let horizontal := hatPins layout.hatsX
  let vertical := hatPins layout.hatsY
  [[.constant (probeShift index),.add input.x base,.add input.y base],
    probeDigitsGates input.rails layout.digitsX (base+1) cuts,
    probeDigitsGates input.rails layout.digitsY (base+2) cuts,
    decodeAddressGates layout.decodeX input.rails.zero xPins,
    decodeAddressGates layout.decodeY input.rails.zero yPins,
    colorCircuit.gatesOn layout.colorGateBase (xPins++yPins),
    axisHatGates layout.hatsX input.rails.zero input.rails.one input.x xAddress,
    axisHatGates layout.hatsY input.rails.zero input.rails.one input.y yAddress,
    [.add xAddress yAddress],
    probeSampleGates layout.samples layout.total input.doubleSide input.two colorPins,
    interpolationGates layout.height horizontal vertical (probeSamplesMatrix layout.samples 6),
    interpolationGates layout.horizontal horizontal vertical (probeSamplesMatrix layout.samples 7),
    interpolationGates layout.vertical horizontal vertical (probeSamplesMatrix layout.samples 8)].flatten

theorem probeDigitsPins_length (base width : Nat) : (probeDigitsPins base width).length = width := by
  induction width generalizing base with
  | zero => rfl
  | succ width ih => simp only [probeDigitsPins,List.length_cons,ih]

theorem probeSampleGates_length (base total doubleSide two : Nat) (pins : List Nat) :
    (probeSampleGates base total doubleSide two pins).length = 81 := by
  rw [probeSampleGates,List.length_flatMap]
  have length (indices : List Nat) :
      (indices.map fun i => (sampleGates (base+9*i) total doubleSide two
        ((probeOffsetAt i).1+(probeOffsetAt i).2) (colorPins pins i)).length).sum = 9*indices.length := by
    induction indices with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.map_cons,List.sum_cons,show (sampleGates (base+9*i) total doubleSide two
        ((probeOffsetAt i).1+(probeOffsetAt i).2) (colorPins pins i)).length = 9 from rfl,ih,List.length_cons,Nat.mul_succ]
      omega
  simpa only [List.length_range] using length (List.range 9)

theorem probeArithmeticGates_length (input : ProbeArithmeticInputs) (base index : Nat)
    (cuts : List Nat) (colorCircuit : Circuit) :
    (probeArithmeticGates input base index cuts colorCircuit).length =
      probeArithmeticWidth cuts.length colorCircuit.gates.length := by
  simp only [probeArithmeticGates,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.length_cons,List.length_nil,List.length_append,probeDigitsGates_length,
    decodeAddressGates_length,probeDigitsPins_length,Circuit.gatesOn_length,axisHatGates_length,probeSampleGates_length,
    interpolationGates_length,probeArithmeticWidth]
  omega

end TFNP.MeteredSubdivision
