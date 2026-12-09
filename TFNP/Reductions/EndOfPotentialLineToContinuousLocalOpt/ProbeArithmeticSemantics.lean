import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeSampleSemantics

/-! # A probe with exact Boolean addresses evaluates the three grid stencils -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def ProbeArithmeticInputs.Reads (input : ProbeArithmeticInputs) (values : Nat → ℚ) (side : Nat) (x y : ℚ) : Prop :=
  input.rails.Reads values probeMargin ∧ values input.x = x ∧ values input.y = y ∧
    values input.doubleSide = 2*(side : ℚ) ∧ values input.two = 2 ∧ values 0 = 0

private theorem bitsValue_port (pins : List Nat) (values : Nat → ℚ) (bits : Bits)
    (zero : values 0 = 0) (same : pins.map values = bits.map BooleanArithmetic.bit) (i : Nat) :
    values (pluggedInput pins i) = BooleanArithmetic.bit (bits[i]?.getD false) := by
  have seen := congrArg (fun l : List ℚ => l[i]?.getD 0) same
  rw [List.getElem?_map,List.getElem?_map] at seen
  unfold pluggedInput
  cases left : pins[i]? <;> cases right : bits[i]? <;>
    simp only [left,right,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,zero] at seen ⊢
  all_goals first | exact seen | rfl

theorem probeArithmeticGates_evaluated {ports values : Nat → ℚ} (input : ProbeArithmeticInputs)
    (side base width : Nat) (x y : ℚ) (index : Fin 5) (locatorX locatorY : Nat) (colors : BooleanCircuit)
    (path : ℤ × ℤ → Bool) (read : input.Reads values side x y) (valid : colors.valid = true)
    (lookup : colors.eval (gridAddress width locatorX ++ gridAddress width locatorY) =
      probeOffsets.flatMap (fun shift => colorBits (staircaseColor path
        ((locatorX : ℤ)+shift.1,(locatorY : ℤ)+shift.2))))
    (fitsX : locatorX < 2^width) (fitsY : locatorY < 2^width)
    (exactX : softAddress probeMargin width (x+probeOffset index) = (gridAddress width locatorX).map BooleanArithmetic.bit)
    (exactY : softAddress probeMargin width (y+probeOffset index) = (gridAddress width locatorY).map BooleanArithmetic.bit)
    (evaluated : Evaluated ports values base
      (probeArithmeticGates input base index.val (probeCuts width) (BooleanArithmetic.arithmeticCircuit colors))) :
    let layout := probeArithmeticLayout base width (BooleanArithmetic.arithmeticCircuit colors).gates.length
    let output := probeArithmeticOutputs layout
    values output.left = gridStencil₂ (fun a b => (staircaseColor path (a,b)).height side (a,b)) locatorX locatorY x y ∧
    values output.center = gridStencil₂ (fun a b => (staircaseColor path (a,b)).displacement.1) locatorX locatorY x y ∧
    values output.right = gridStencil₂ (fun a b => (staircaseColor path (a,b)).displacement.2) locatorX locatorY x y := by
  let circuit := BooleanArithmetic.arithmeticCircuit colors
  let layout := probeArithmeticLayout base width circuit.gates.length
  let xPins := probeDigitsPins layout.digitsX width
  let yPins := probeDigitsPins layout.digitsY width
  let xAddr := decodeAddressOutput layout.decodeX input.rails.zero width
  let yAddr := decodeAddressOutput layout.decodeY input.rails.zero width
  let codePins := circuit.outputsOn layout.colorGateBase
  let h := hatPins layout.hatsX
  let v := hatPins layout.hatsY
  obtain ⟨rails,xValue,yValue,doubleSide,two,zero⟩ := read
  have zeroRail := rails.1
  have oneRail := rails.2.1
  unfold probeArithmeticGates at evaluated
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,probeCuts_length] at evaluated
  obtain ⟨shift,rest⟩ := evaluated.append
  change Evaluated ports values layout.digitsX _ at rest
  obtain ⟨xDigits,rest⟩ := rest.append
  rw [probeDigitsGates_length,probeCuts_length] at rest
  change Evaluated ports values layout.digitsY _ at rest
  obtain ⟨yDigits,rest⟩ := rest.append
  rw [probeDigitsGates_length,probeCuts_length] at rest
  change Evaluated ports values layout.decodeX (decodeAddressGates layout.decodeX input.rails.zero xPins ++ _) at rest
  obtain ⟨xDecode,rest⟩ := rest.append
  rw [decodeAddressGates_length,probeDigitsPins_length] at rest
  change Evaluated ports values layout.decodeY (decodeAddressGates layout.decodeY input.rails.zero yPins ++ _) at rest
  obtain ⟨yDecode,rest⟩ := rest.append
  rw [decodeAddressGates_length,probeDigitsPins_length] at rest
  change Evaluated ports values layout.colorGateBase (circuit.gatesOn layout.colorGateBase (xPins++yPins) ++ _) at rest
  obtain ⟨query,rest⟩ := rest.append
  rw [Circuit.gatesOn_length] at rest
  change Evaluated ports values layout.hatsX _ at rest
  obtain ⟨xHats,rest⟩ := rest.append
  rw [axisHatGates_length] at rest
  change Evaluated ports values layout.hatsY _ at rest
  obtain ⟨yHats,rest⟩ := rest.append
  rw [axisHatGates_length] at rest
  change Evaluated ports values layout.total ([.add xAddr yAddr] ++ _) at rest
  obtain ⟨total,rest⟩ := rest.append
  change Evaluated ports values layout.samples _ at rest
  obtain ⟨samples,rest⟩ := rest.append
  rw [probeSampleGates_length] at rest
  change Evaluated ports values layout.height _ at rest
  obtain ⟨interpH,rest⟩ := rest.append
  rw [interpolationGates_length] at rest
  change Evaluated ports values layout.horizontal _ at rest
  obtain ⟨interpX,interpY⟩ := rest.append
  rw [interpolationGates_length] at interpY
  change Evaluated ports values layout.vertical _ at interpY
  have shiftVal : values base = (probeShift index.val).toRat := shift 0 (by change 0 < 3; decide)
  rw [probeShift,Rational.normalize_toRat,Rational.toRat_eq_div] at shiftVal
  have offset : values base = probeOffset index := by
    simpa only [probeOffset,Int.cast_natCast,Nat.cast_ofNat] using shiftVal
  have shiftedX : values (base+1) = values input.x+values base := shift 1 (by change 1 < 3; decide)
  have shiftedY : values (base+2) = values input.y+values base := shift 2 (by change 2 < 3; decide)
  have bitsX := probeDigits_evaluated input.rails layout.digitsX (base+1) width probeMargin rails xDigits
  have bitsY := probeDigits_evaluated input.rails layout.digitsY (base+2) width probeMargin rails yDigits
  rw [shiftedX,xValue,offset,exactX] at bitsX
  rw [shiftedY,yValue,offset,exactY] at bitsY
  have evalAddrX : values xAddr = (locatorX : ℚ) := by
    unfold xAddr
    rw [← probeDigitsPins_length layout.digitsX width]
    exact (decodeAddressGates_on_bits layout.decodeX input.rails.zero xPins _ zeroRail bitsX xDecode).trans
      (congrArg (fun n : Nat => (n : ℚ)) (fromProbeBits_address _ _ fitsX))
  have evalAddrY : values yAddr = (locatorY : ℚ) := by
    unfold yAddr
    rw [← probeDigitsPins_length layout.digitsY width]
    exact (decodeAddressGates_on_bits layout.decodeY input.rails.zero yPins _ zeroRail bitsY yDecode).trans
      (congrArg (fun n : Nat => (n : ℚ)) (fromProbeBits_address _ _ fitsY))
  have encoded : (xPins++yPins).map values =
      (gridAddress width locatorX ++ gridAddress width locatorY).map BooleanArithmetic.bit := by
    rw [List.map_append,List.map_append,bitsX,bitsY]
  have found := BooleanArithmetic.arithmeticCircuit_evaluated colors valid _
    _ _ query.gatesOn (bitsValue_port (xPins++yPins) values _ zero encoded)
  have foundAtPins : codePins.map values = (colors.eval (gridAddress width locatorX ++ gridAddress width locatorY)).map
      BooleanArithmetic.bit := by
    simpa only [codePins,Circuit.outputsOn,List.map_map,Function.comp_def] using found
  rw [lookup] at foundAtPins
  have totalVal : values layout.total = values xAddr+values yAddr := total 0 (by change 0 < 1; decide)
  rw [evalAddrX,evalAddrY] at totalVal
  have xWeights := axisHatGates_evaluated layout.hatsX input.rails.zero input.rails.one input.x xAddr zeroRail oneRail xHats
  have yWeights := axisHatGates_evaluated layout.hatsY input.rails.zero input.rails.one input.y yAddr zeroRail oneRail yHats
  rw [xValue,evalAddrX] at xWeights
  rw [yValue,evalAddrY] at yWeights
  have xReady : h.Hats values x locatorX := by
    simpa only [h,StencilPins.Hats,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one] using xWeights
  have yReady : v.Hats values y locatorY := by
    simpa only [v,StencilPins.Hats,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one] using yWeights
  have center : values layout.total = ((locatorX : ℤ) : ℚ)+((locatorY : ℤ) : ℚ) :=
    by simpa only [Int.cast_natCast] using totalVal
  obtain ⟨heightSamples,hSamples,vSamples⟩ :=
    probeSampleGates_evaluated layout.samples layout.total input.doubleSide input.two side codePins path locatorX locatorY
      center doubleSide two foundAtPins samples
  exact ⟨interpolationGates_evaluated layout.height h v _ _ _ _ x y xReady yReady heightSamples interpH,
    interpolationGates_evaluated layout.horizontal h v _ _ _ _ x y xReady yReady hSamples interpX,
    interpolationGates_evaluated layout.vertical h v _ _ _ _ x y xReady yReady vSamples interpY⟩

end TFNP.MeteredSubdivision
