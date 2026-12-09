import TFNP.Data.Circuit.BooleanToArithmeticWeights
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeStencilWeights

/-! # A uniform weight bound for each independent arithmetic probe -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def ProbeArithmeticInputs.Light (input : ProbeArithmeticInputs) (weights : Nat → Nat) : Prop :=
  (weights input.rails.zero ≤ 1 ∧ weights input.rails.one ≤ 1 ∧
    weights input.rails.margin ≤ 1 ∧ weights input.rails.reciprocal ≤ 1) ∧
  weights input.x ≤ 2 ∧ weights input.y ≤ 2 ∧ weights input.two ≤ 1 ∧
  weights input.doubleSide ≤ 1 ∧ weights 0 ≤ 1

def probeArithmeticWeightLimit (width : Nat) : Nat := 4*(2+2*width)

theorem probeArithmeticWeights (weights : Nat → Nat) (input : ProbeArithmeticInputs)
    (base index : Nat) (cuts : List Nat) (colors : BooleanCircuit)
    (low : input.Light weights) (valid : colors.valid = true) (widthIn : colors.inputWidth = 2*cuts.length)
    (evaluated : Weighted weights base
      (probeArithmeticGates input base index cuts (BooleanArithmetic.arithmeticCircuit colors))) :
    WordWeights weights base (probeArithmeticWidth cuts.length (BooleanArithmetic.arithmeticCircuit colors).gates.length)
      (probeArithmeticWeightLimit cuts.length) := by
  let circuit := BooleanArithmetic.arithmeticCircuit colors
  let width := cuts.length
  let layout := probeArithmeticLayout base width circuit.gates.length
  let cap := 2+2*width
  let target := 4*cap
  let xPins := probeDigitsPins layout.digitsX width
  let yPins := probeDigitsPins layout.digitsY width
  let xAddr := decodeAddressOutput layout.decodeX input.rails.zero width
  let yAddr := decodeAddressOutput layout.decodeY input.rails.zero width
  let flags := circuit.outputsOn layout.colorGateBase
  let h := hatPins layout.hatsX
  let v := hatPins layout.hatsY
  have capPos : 1 ≤ cap := by dsimp only [cap]; omega
  have capBig : cap ≤ target := by dsimp only [target]; omega
  obtain ⟨rails,xWeight,yWeight,two,size,fallback⟩ := low
  unfold probeArithmeticGates at evaluated
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at evaluated
  obtain ⟨shift,rest⟩ := evaluated.append
  change Weighted weights layout.digitsX _ at rest
  obtain ⟨dx,rest⟩ := rest.append
  rw [probeDigitsGates_length] at rest
  change Weighted weights layout.digitsY _ at rest
  obtain ⟨dy,rest⟩ := rest.append
  rw [probeDigitsGates_length] at rest
  change Weighted weights layout.decodeX (decodeAddressGates layout.decodeX input.rails.zero xPins ++ _) at rest
  obtain ⟨ex,rest⟩ := rest.append
  rw [decodeAddressGates_length,probeDigitsPins_length] at rest
  change Weighted weights layout.decodeY (decodeAddressGates layout.decodeY input.rails.zero yPins ++ _) at rest
  obtain ⟨ey,rest⟩ := rest.append
  rw [decodeAddressGates_length,probeDigitsPins_length] at rest
  change Weighted weights layout.colorGateBase (circuit.gatesOn layout.colorGateBase (xPins++yPins) ++ _) at rest
  obtain ⟨query,rest⟩ := rest.append
  rw [Circuit.gatesOn_length] at rest
  change Weighted weights layout.hatsX _ at rest
  obtain ⟨hasX,rest⟩ := rest.append
  rw [axisHatGates_length] at rest
  change Weighted weights layout.hatsY _ at rest
  obtain ⟨hasY,rest⟩ := rest.append
  rw [axisHatGates_length] at rest
  change Weighted weights layout.total ([.add xAddr yAddr] ++ _) at rest
  obtain ⟨total,suffix⟩ := rest.append
  change Weighted weights layout.samples _ at suffix
  obtain ⟨samples,suffix⟩ := suffix.append
  rw [probeSampleGates_length] at suffix
  change Weighted weights layout.height _ at suffix
  obtain ⟨interpH,suffix⟩ := suffix.append
  rw [interpolationGates_length] at suffix
  change Weighted weights layout.horizontal _ at suffix
  obtain ⟨interpX,interpY⟩ := suffix.append
  rw [interpolationGates_length] at interpY
  change Weighted weights layout.vertical _ at interpY
  have z0 := rails.1
  have o0 := rails.2.1
  have offset : weights base = 1 := shift 0 (by change 0 < 3; decide)
  have first : weights (base+1) = max (weights input.x) (weights base) := shift 1 (by change 1 < 3; decide)
  have second : weights (base+2) = max (weights input.y) (weights base) := shift 2 (by change 2 < 3; decide)
  have shiftX : weights (base+1) ≤ 2 := first ▸ max_le xWeight (by omega)
  have shiftY : weights (base+2) ≤ 2 := second ▸ max_le yWeight (by omega)
  have sCap : WordWeights weights base 3 2 := by
    intro i near
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [Nat.add_zero,offset]; decide
    · exact shiftX
    · exact shiftY
  have digitsX := probeDigitsWeights weights input.rails layout.digitsX (base+1) 2 cuts (by decide) shiftX rails dx
  have digitsY := probeDigitsWeights weights input.rails layout.digitsY (base+2) 2 cuts (by decide) shiftY rails dy
  have pinX : ∀ j ∈ xPins, weights j ≤ cap := fun j used =>
    digitsX.read (probeDigitsPins_atLeast _ _ j used) (probeDigitsPins_bounded _ _ j used)
  have pinY : ∀ j ∈ yPins, weights j ≤ cap := fun j used =>
    digitsY.read (probeDigitsPins_atLeast _ _ j used) (probeDigitsPins_bounded _ _ j used)
  obtain ⟨addrX,addrValX⟩ := decodeAddressWeights weights layout.decodeX input.rails.zero cap xPins
    (z0.trans capPos) pinX ex
  obtain ⟨addrY,addrValY⟩ := decodeAddressWeights weights layout.decodeY input.rails.zero cap yPins
    (z0.trans capPos) pinY ey
  rw [probeDigitsPins_length] at addrValX addrValY
  have pinsLen : (xPins++yPins).length = circuit.inputs.length := by
    change (xPins++yPins).length = colors.inputWidth
    rw [List.length_append,probeDigitsPins_length,probeDigitsPins_length,widthIn,two_mul]
  have queryValid := (Bool.and_eq_true_iff.mp (BooleanArithmetic.arithmeticCircuit_valid colors valid)).1
  rw [← pinsLen] at queryValid
  have qCap : WordWeights weights layout.colorGateBase circuit.gates.length cap :=
    query.onWires_bound queryValid (BooleanArithmetic.arithmeticCircuit_nonMultiplying colors) cap capPos
      (fun j present => (List.mem_append.mp present).elim (pinX j) (pinY j))
  have flagsCap : ∀ j ∈ flags, weights j ≤ cap := by
    intro j member
    obtain ⟨i,isOutput,rfl⟩ := List.mem_map.mp member
    have high := circuit.outputsOn_bounded (BooleanArithmetic.arithmeticCircuit_valid colors valid)
      layout.colorGateBase (xPins++yPins) _ member
    rw [circuit.gatesOn_length] at high
    exact qCap.read (Nat.le_add_right ..) high
  have atLeastTwo : 2 ≤ cap := by dsimp only [cap]; omega
  obtain ⟨weightsX,xHats⟩ := axisHatWeight weights layout.hatsX input.rails.zero input.rails.one input.x xAddr cap
    (z0.trans capPos) (o0.trans capPos) (xWeight.trans atLeastTwo) addrValX hasX
  obtain ⟨weightsY,yHats⟩ := axisHatWeight weights layout.hatsY input.rails.zero input.rails.one input.y yAddr cap
    (z0.trans capPos) (o0.trans capPos) (yWeight.trans atLeastTwo) addrValY hasY
  have totalEq : weights layout.total = max (weights xAddr) (weights yAddr) := total 0 (by change 0 < 1; decide)
  have totalVal : weights layout.total ≤ cap := totalEq ▸ max_le addrValX addrValY
  have totalBound : WordWeights weights layout.total 1 cap := by
    intro k k0
    have h : k = 0 := by omega
    simpa only [h,Nat.add_zero] using totalVal
  have sampleW := probeSampleWeights weights layout.samples layout.total input.doubleSide input.two cap flags
    capPos totalVal (size.trans capPos) (two.trans capPos) (fallback.trans capPos) flagsCap samples
  have matrix (n : Nat) (near : n < 9) : (probeSamplesMatrix layout.samples n).Bounded weights (2*cap) := by
    simp only [StencilMatrix.Bounded,StencilPins.Bounded,probeSamplesMatrix]
    exact ⟨⟨sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega)⟩,
      ⟨sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega)⟩,
      ⟨sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega),sampleW.read (by omega) (by omega)⟩⟩
  have height := interpolationWeight weights layout.height cap h v _ xHats yHats (matrix 6 (by decide)) interpH
  have horizontal := interpolationWeight weights layout.horizontal cap h v _ xHats yHats (matrix 7 (by decide)) interpX
  have vertical := interpolationWeight weights layout.vertical cap h v _ xHats yHats (matrix 8 (by decide)) interpY
  rw [probeDigitsPins_length] at addrX addrY
  have merge := (sCap.mono (atLeastTwo.trans capBig)).append
    ((digitsX.mono capBig).append ((digitsY.mono capBig).append
      ((addrX.mono capBig).append ((addrY.mono capBig).append
        ((qCap.mono capBig).append ((weightsX.mono capBig).append ((weightsY.mono capBig).append
          ((totalBound.mono capBig).append ((sampleW.mono (by dsimp only [target]; omega)).append
            (height.append (horizontal.append vertical)))))))))))
  convert merge using 1
  · dsimp only [width,probeArithmeticWidth,circuit]
    omega
  · rfl

end TFNP.MeteredSubdivision
