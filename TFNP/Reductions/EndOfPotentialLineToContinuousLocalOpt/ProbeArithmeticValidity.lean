import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticBlock

/-! # Wire bounds for the combined probe block -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def ProbeArithmeticInputs.Before (input : ProbeArithmeticInputs) (base : Nat) : Prop :=
  input.rails.Before base ∧ input.x < base ∧ input.y < base ∧ input.two < base ∧ input.doubleSide < base

private theorem ProbeRails.Before.mono {rails : ProbeRails} {a b : Nat}
    (ready : rails.Before a) (later : a ≤ b) : rails.Before b :=
  ⟨ready.1.trans_le later,ready.2.1.trans_le later,ready.2.2.1.trans_le later,ready.2.2.2.trans_le later⟩

theorem probeArithmeticOutputs_before (base width colorGateCount : Nat) :
    (probeArithmeticOutputs (probeArithmeticLayout base width colorGateCount)).Before
      (base+probeArithmeticWidth width colorGateCount) := by
  simp only [probeArithmeticOutputs,probeArithmeticLayout,probeArithmeticWidth,StencilPins.Before]
  omega

private theorem colorPins_before (pins : List Nat) (idx base : Nat) (basePos : 0 < base)
    (ready : ∀ pin ∈ pins, pin < base) : (colorPins pins idx).Before base := by
  have any (i : Nat) : pins[i]?.getD 0 < base := by
    cases seen : pins[i]? with
    | none => exact basePos
    | some found => exact ready found (List.mem_of_getElem? seen)
  exact ⟨any _,any _,any _,any _,any _⟩

private theorem probeSampleGates_valid (ports base total doubleSide two : Nat) (pins : List Nat)
    (totalReady : total < base) (sideReady : doubleSide < base) (twoReady : two < base)
    (pinsReady : ∀ i ∈ pins, i < base) :
    validGates ports base (probeSampleGates base total doubleSide two pins) = true := by
  unfold probeSampleGates
  rw [List.range_eq_range']
  let block := fun i => sampleGates (base+9*i) total doubleSide two
    ((probeOffsetAt i).1+(probeOffsetAt i).2) (colorPins pins i)
  have count (i : Nat) : (block i).length = 9 := rfl
  have each (i : Nat) (hi : i ∈ List.range' 0 9) :
      validGates ports (base+9*i) (block i) = true := by
    have grows : base ≤ base+9*i := Nat.le_add_right ..
    exact sampleGates_valid ports (base+9*i) total doubleSide two _ _
      (totalReady.trans_le grows) (sideReady.trans_le grows) (twoReady.trans_le grows)
      (colorPins_before pins i _ (Nat.zero_lt_of_lt (totalReady.trans_le grows))
        (fun j present => (pinsReady j present).trans_le grows))
  simpa only [Nat.mul_zero,Nat.add_zero] using validGates_rangeBlocks (base := base) (first := 0) count each

private theorem probeSamplesMatrix_before (base lane : Nat) (within : lane < 9) :
    (probeSamplesMatrix base lane).Before (base+81) := by
  simp only [probeSamplesMatrix,StencilMatrix.Before,StencilPins.Before]
  omega

private theorem StencilPins.Before.later {pins : StencilPins} {a b : Nat}
    (ready : pins.Before a) (after : a ≤ b) : pins.Before b :=
  ⟨ready.1.trans_le after,ready.2.1.trans_le after,ready.2.2.trans_le after⟩

private theorem StencilMatrix.Before.later {pins : StencilMatrix} {a b : Nat}
    (ready : pins.Before a) (after : a ≤ b) : pins.Before b :=
  ⟨ready.1.later after,ready.2.1.later after,ready.2.2.later after⟩

theorem probeArithmeticGates_valid (input : ProbeArithmeticInputs) (ports base index : Nat)
    (cuts : List Nat) (colorCircuit : Circuit) (before : input.Before base)
    (valid : colorCircuit.valid = true) (widthIn : colorCircuit.inputs.length = 2*cuts.length) :
    validGates ports base (probeArithmeticGates input base index cuts colorCircuit) = true := by
  let width := cuts.length
  let layout := probeArithmeticLayout base width colorCircuit.gates.length
  let xPins := probeDigitsPins layout.digitsX width
  let yPins := probeDigitsPins layout.digitsY width
  let xAddr := decodeAddressOutput layout.decodeX input.rails.zero width
  let yAddr := decodeAddressOutput layout.decodeY input.rails.zero width
  let colors := colorCircuit.outputsOn layout.colorGateBase
  let h := hatPins layout.hatsX
  let v := hatPins layout.hatsY
  obtain ⟨rails,xReady,yReady,twoReady,sideReady⟩ := before
  have shifted : validGates ports base [.constant (probeShift index),.add input.x base,.add input.y base] = true := by
    simp only [validGates,Gate.ready,probeShift,Rational.normalize_valid,Bool.and_eq_true_iff,Bool.and_true,Bool.true_and,
      decide_eq_true_eq]
    omega
  have digitsX := probeDigitsGates_valid input.rails ports layout.digitsX (base+1) cuts
    (by dsimp only [layout,probeArithmeticLayout]; omega) (rails.mono (by dsimp only [layout,probeArithmeticLayout]; omega))
  have digitsY := probeDigitsGates_valid input.rails ports layout.digitsY (base+2) cuts
    (by dsimp only [layout,probeArithmeticLayout]; omega) (rails.mono (by dsimp only [layout,probeArithmeticLayout]; omega))
  have xDecodedPins : ∀ i ∈ xPins, i < layout.decodeX := by
    intro i present
    have bound := probeDigitsPins_bounded layout.digitsX width i present
    dsimp only [layout,probeArithmeticLayout] at bound ⊢
    omega
  have yDecodedPins : ∀ i ∈ yPins, i < layout.decodeY := by
    intro i present
    have bound := probeDigitsPins_bounded layout.digitsY width i present
    dsimp only [layout,probeArithmeticLayout] at bound ⊢
    omega
  have railX : input.rails.zero < layout.decodeX := by
    have z := rails.1
    dsimp only [layout,probeArithmeticLayout]
    omega
  have railY : input.rails.zero < layout.decodeY := by
    have z := rails.1
    dsimp only [layout,probeArithmeticLayout]
    omega
  have decodeX := decodeAddressGates_valid ports layout.decodeX input.rails.zero xPins railX xDecodedPins
  have decodeY := decodeAddressGates_valid ports layout.decodeY input.rails.zero yPins railY yDecodedPins
  have queryReady : ∀ i ∈ xPins ++ yPins, i < layout.colorGateBase := by
    intro i present
    rcases List.mem_append.mp present with l | r
    · exact (xDecodedPins i l).trans_le (by dsimp only [layout,probeArithmeticLayout]; omega)
    · exact (yDecodedPins i r).trans_le (by dsimp only [layout,probeArithmeticLayout]; omega)
  have colorsValid := colorCircuit.gatesOn_valid valid ports layout.colorGateBase (xPins++yPins)
    (by rw [List.length_append,probeDigitsPins_length,probeDigitsPins_length,widthIn,two_mul]) queryReady
  have past (i : Nat) (hi : i < base) : i < layout.hatsX := by dsimp only [layout,probeArithmeticLayout]; omega
  have pastY (i : Nat) (hi : i < layout.hatsX) : i < layout.hatsY := by dsimp only [layout,probeArithmeticLayout] at hi ⊢; omega
  have xAddrReady : xAddr < layout.hatsX := by
    have bound := decodeAddressOutput_bound layout.decodeX input.rails.zero width railX
    dsimp only [layout,probeArithmeticLayout] at bound ⊢
    exact bound.trans_le (by omega)
  have yAddrReady : yAddr < layout.hatsX := by
    have bound := decodeAddressOutput_bound layout.decodeY input.rails.zero width railY
    dsimp only [layout,probeArithmeticLayout] at bound ⊢
    exact bound.trans_le (by omega)
  have hatsX := axisHatGates_valid ports layout.hatsX input.rails.zero input.rails.one input.x xAddr
    (past _ rails.1) (past _ rails.2.1) (past _ xReady) xAddrReady
  have hatsY := axisHatGates_valid ports layout.hatsY input.rails.zero input.rails.one input.y yAddr
    (pastY _ (past _ rails.1)) (pastY _ (past _ rails.2.1)) (pastY _ (past _ yReady)) (pastY _ yAddrReady)
  have totals : validGates ports layout.total [.add xAddr yAddr] = true := by
    simp only [validGates,Gate.ready,Bool.and_true,Bool.and_eq_true_iff,decide_eq_true_eq]
    dsimp only [layout,probeArithmeticLayout] at xAddrReady yAddrReady ⊢
    omega
  have decodePins : ∀ i ∈ colors, i < layout.samples := by
    intro i present
    have bound := colorCircuit.outputsOn_bounded valid layout.colorGateBase (xPins++yPins) i present
    rw [colorCircuit.gatesOn_length] at bound
    dsimp only [layout,probeArithmeticLayout] at bound ⊢
    omega
  have samples := probeSampleGates_valid ports layout.samples layout.total input.doubleSide input.two colors
    (by dsimp only [layout,probeArithmeticLayout]; omega) (by dsimp only [layout,probeArithmeticLayout]; omega)
    (by dsimp only [layout,probeArithmeticLayout]; omega) decodePins
  have hatsReadyX : h.Before layout.height := (hatPins_before _).later (by dsimp only [layout,probeArithmeticLayout]; omega)
  have hatsReadyY : v.Before layout.height := (hatPins_before _).later (by dsimp only [layout,probeArithmeticLayout]; omega)
  have resultHeight := interpolationGates_valid ports layout.height h v (probeSamplesMatrix layout.samples 6)
    hatsReadyX hatsReadyY (probeSamplesMatrix_before _ _ (by decide))
  have resultX := interpolationGates_valid ports layout.horizontal h v (probeSamplesMatrix layout.samples 7)
    (hatsReadyX.later (by dsimp only [layout,probeArithmeticLayout]; omega))
    (hatsReadyY.later (by dsimp only [layout,probeArithmeticLayout]; omega))
    ((probeSamplesMatrix_before _ _ (by decide)).later (by dsimp only [layout,probeArithmeticLayout]; omega))
  have resultY := interpolationGates_valid ports layout.vertical h v (probeSamplesMatrix layout.samples 8)
    (hatsReadyX.later (by dsimp only [layout,probeArithmeticLayout]; omega))
    (hatsReadyY.later (by dsimp only [layout,probeArithmeticLayout]; omega))
    ((probeSamplesMatrix_before _ _ (by decide)).later (by dsimp only [layout,probeArithmeticLayout]; omega))
  unfold probeArithmeticGates
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,validGates_append,
    List.length_cons,List.length_nil,probeDigitsGates_length,decodeAddressGates_length,
    probeDigitsPins_length,Circuit.gatesOn_length,axisHatGates_length,probeSampleGates_length,interpolationGates_length,
    shifted,Bool.true_and]
  dsimp only [layout,probeArithmeticLayout,width,xPins,yPins,xAddr,yAddr,colors,h,v] at *
  simp only [digitsX,digitsY,decodeX,decodeY,colorsValid,hatsX,hatsY,totals,samples,resultHeight,resultX,resultY,
    Bool.true_and]

end TFNP.MeteredSubdivision
