import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticWeights
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitValidity

/-! # The weighted arithmetic verifier accepts the generated weight vectors -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

private theorem staircaseInitialWeights (weights : Nat → Nat) (side : Nat)
    (stages : Weighted weights 0 (staircaseConstants side)) :
    staircaseInputRails.Light weights ∧ WordWeights weights 0 15 2 ∧
      weights 1 = 1 ∧ weights 7 = 1 ∧ weights 8 = 1 ∧ weights 9 = 1 := by
  have w0 : weights 0 = 1 := stages 0 (by change 0 < 15; decide)
  have w1 : weights 1 = 1 := stages 1 (by change 1 < 15; decide)
  have w2 : weights 2 = 1 := stages 2 (by change 2 < 15; decide)
  have w3 : weights 3 = 1 := stages 3 (by change 3 < 15; decide)
  have w4 : weights 4 = 1 := stages 4 (by change 4 < 15; decide)
  have w5 : weights 5 = 1 := stages 5 (by change 5 < 15; decide)
  have w6 : weights 6 = 1 := stages 6 (by change 6 < 15; decide)
  have w7 : weights 7 = 1 := stages 7 (by change 7 < 15; decide)
  have w8 : weights 8 = 1 := stages 8 (by change 8 < 15; decide)
  have w9 : weights 9 = 1 := stages 9 (by change 9 < 15; decide)
  have w10 : weights 10 = 1 := stages 10 (by change 10 < 15; decide)
  have w11 : weights 11 = 1 := stages 11 (by change 11 < 15; decide)
  have w12 : weights 12 = 1 := stages 12 (by change 12 < 15; decide)
  have w13 : weights 13 = weights 5+weights 10 := stages 13 (by change 13 < 15; decide)
  have w14 : weights 14 = weights 5+weights 11 := stages 14 (by change 14 < 15; decide)
  refine ⟨?_,?_,w1,w7,w8,w9⟩
  · simp only [ProbeArithmeticInputs.Light,staircaseInputRails,w0,w1,w2,w3,w4,w6,w13,w14,w5,w10,w11]
    decide
  · intro i near
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
        i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.zero_add,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14] <;> decide

private theorem staircaseBodyWeights (weights : Nat → Nat) (side : Nat) (cuts : List Nat) (colors : BooleanCircuit)
    (valid : colors.valid = true) (width : colors.inputWidth = 2*cuts.length)
    (read : Weighted weights 0 (staircaseBody side cuts (BooleanArithmetic.arithmeticCircuit colors))) :
    WordWeights weights 0 (staircaseBody side cuts (BooleanArithmetic.arithmeticCircuit colors)).length
        (probeArithmeticWeightLimit cuts.length) ∧
      weights 1 = 1 ∧ weights 7 = 1 ∧ weights 8 = 1 ∧ weights 9 = 1 := by
  let circuit := BooleanArithmetic.arithmeticCircuit colors
  let stride := probeArithmeticWidth cuts.length circuit.gates.length
  let cap := probeArithmeticWeightLimit cuts.length
  let probes := fun i => probeArithmeticGates staircaseInputRails (15+stride*i) i cuts circuit
  obtain ⟨initial,steps⟩ := read.append
  obtain ⟨light,leading,w1,w7,w8,w9⟩ := staircaseInitialWeights weights side initial
  have probeLengths (i : Nat) : (probes i).length = stride := probeArithmeticGates_length ..
  change Weighted weights 15 ((List.range 5).flatMap probes) at steps
  rw [List.range_eq_range'] at steps
  have probeBank : WordWeights weights 15 (5*stride) cap := by
    intro index small
    let probe := index/stride
    let lane := index%stride
    have nonzero : 0 < stride := by dsimp only [stride,probeArithmeticWidth]; omega
    have range : probe < 5 := by
      apply (Nat.div_lt_iff_lt_mul nonzero).mpr
      exact small
    have values := Weighted.rangeBlocks probeLengths (base := 15) (first := 0)
      (by simpa only [Nat.mul_zero,Nat.add_zero] using steps) probe
      (by rw [← List.range_eq_range']; exact List.mem_range.mpr range)
    have weightsByProbe := probeArithmeticWeights weights staircaseInputRails (15+stride*probe) probe cuts colors
      light valid width values
    have inside : lane < stride := Nat.mod_lt _ nonzero
    rw [show 15+index = 15+stride*probe+lane by dsimp only [probe,lane]; rw [Nat.add_assoc,Nat.div_add_mod]]
    exact weightsByProbe lane inside
  have larger : 2 ≤ cap := by dsimp only [cap,probeArithmeticWeightLimit]; omega
  rw [staircaseBody_length]
  exact ⟨(leading.mono larger).append probeBank,w1,w7,w8,w9⟩

private theorem sortedProbeWeights (weights : Nat → Nat) (ports base cap : Nat) (pins : List Nat)
    (width : pins.length = 5) (capPos : 1 ≤ cap)
    (available : ∀ i ∈ pins, i < base) (earlier : ∀ i < base, weights i ≤ cap)
    (steps : Weighted weights base (sortNetwork (base,pins)).gates) :
    WordWeights weights base 20 cap ∧ weights (medianProbePin (sortNetwork (base,pins))) ≤ cap := by
  let block := sortNetwork (base,pins)
  have wiring := sortNetwork_wiring ports base pins available
  have affine : NonMultiplying block.gates := by
    intro a b inside
    obtain ⟨i,j,h | h⟩ := wiring.comparisons _ inside <;> contradiction
  have size : block.gates.length = 20 := by rw [sortNetwork_gateCount,width]
  have inside := steps.nonMultiplying_bound wiring.valid affine cap capPos earlier
  rw [size] at inside
  refine ⟨inside,?_⟩
  have upper := medianProbePin_bound ports base pins width available
  by_cases prior : medianProbePin block < base
  · exact earlier _ prior
  · exact WordWeights.read inside (le_of_not_gt prior) upper

private theorem enoughWeightRoom (length width colorGateCount : Nat)
    (large : 15+5*probeArithmeticWidth width colorGateCount ≤ length) :
    probeArithmeticWeightLimit width+2 ≤ (length+1)*(length+1) := by
  have room : probeArithmeticWeightLimit width+2 ≤ length+1 := by
    dsimp only [probeArithmeticWidth,probeArithmeticWeightLimit] at large ⊢
    omega
  exact room.trans (by nlinarith)

theorem staircasePotentialCircuit_weights (side : Nat) (cuts : List Nat) (colors : BooleanCircuit)
    (positive : 0 < side) (valid : colors.valid = true) (width : colors.inputWidth = 2*cuts.length) :
    let c := staircasePotentialCircuit side cuts (BooleanArithmetic.arithmeticCircuit colors)
    c.checkWeights (evaluateWeights [] c.gates) = true := by
  let colorCircuit := BooleanArithmetic.arithmeticCircuit colors
  let body := staircaseBody side cuts colorCircuit
  let pins := (staircaseProbeOutputs cuts colorCircuit).map StencilPins.left
  let median := sortNetwork (body.length,pins)
  let finish := [Gate.mul (medianProbePin median) 8,.sub 1 median.next]
  let c := staircasePotentialCircuit side cuts colorCircuit
  let weights := readWeight (evaluateWeights [] c.gates)
  let cap := probeArithmeticWeightLimit cuts.length
  have colorValid := BooleanArithmetic.arithmeticCircuit_valid colors valid
  have circuitValid := staircasePotentialCircuit_valid side cuts colorCircuit positive colorValid width
  have stages : Weighted weights 0 ((body++median.gates)++finish) := c.weighted circuitValid
  obtain ⟨before,final⟩ := stages.append
  obtain ⟨initial,middle⟩ := before.append
  rw [Nat.zero_add] at middle
  rw [Nat.zero_add,List.length_append,← sortNetwork_next] at final
  change Weighted weights median.next finish at final
  obtain ⟨bodyWeights,w1,_,w8,_⟩ := staircaseBodyWeights weights side cuts colors valid width initial
  have pinsReady : ∀ i ∈ pins, i < body.length := by
    intro i present
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp present
    exact (staircaseProbeOutputs_before side cuts colorCircuit p listed).1
  have widthPins : pins.length = 5 := by simp only [pins,List.length_map,staircaseProbeOutputs_length]
  have capPos : 1 ≤ cap := by dsimp only [cap,probeArithmeticWeightLimit]; omega
  obtain ⟨medianWeights,choice⟩ := sortedProbeWeights weights 3 body.length cap pins widthPins
    capPos pinsReady (fun j hi => by simpa only [Nat.zero_add] using bodyWeights j hi) middle
  have atResult : weights median.next = weights (medianProbePin median)+weights 8 :=
    final 0 (by change 0 < 2; decide)
  have atOutput : weights (median.next+1) = max (weights 1) (weights median.next) :=
    final 1 (by change 1 < 2; decide)
  change weights (medianProbePin median) ≤ cap at choice
  have resultBound : weights median.next ≤ cap+1 := by rw [atResult,w8]; exact Nat.add_le_add_right choice 1
  have outputBound : weights (median.next+1) ≤ cap+1 := atOutput ▸ max_le (by omega) resultBound
  have tail : WordWeights weights median.next 2 (cap+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · simpa only [Nat.add_zero] using resultBound.trans (Nat.le_succ _)
    · exact outputBound.trans (Nat.le_succ _)
  have startPlus : WordWeights weights 0 (body.length+20) (cap+2) :=
    (bodyWeights.mono (by omega)).append (by simpa only [Nat.zero_add] using medianWeights.mono (show cap ≤ cap+2 by omega))
  have next : median.next = body.length+20 := by rw [sortNetwork_next,sortNetwork_gateCount,widthPins]
  have all := startPlus.append (by simpa only [Nat.zero_add,← next] using tail)
  have length : c.gates.length = body.length+20+2 := by
    change ((body++median.gates)++finish).length = _
    rw [List.length_append,List.length_append,sortNetwork_gateCount,widthPins]
    rfl
  have large : 15+5*probeArithmeticWidth cuts.length colorCircuit.gates.length ≤ c.gates.length := by
    rw [← staircaseBody_length side cuts colorCircuit]
    change body.length ≤ c.gates.length
    rw [length]
    omega
  apply Circuit.checkWeights_evaluated c circuitValid
  intro i hi
  have bounded := all i (by rwa [← length])
  have ceiling := enoughWeightRoom c.gates.length cuts.length colorCircuit.gates.length large
  exact (by simpa only [Nat.zero_add] using bounded.trans ceiling :
    weights i ≤ (c.gates.length+1)*(c.gates.length+1))

theorem staircaseUpdateCircuit_weights (side : Nat) (cuts : List Nat) (colors : BooleanCircuit)
    (positive : 0 < side) (valid : colors.valid = true) (width : colors.inputWidth = 2*cuts.length) :
    let c := staircaseUpdateCircuit side cuts (BooleanArithmetic.arithmeticCircuit colors)
    c.checkWeights (evaluateWeights [] c.gates) = true := by
  let colorCircuit := BooleanArithmetic.arithmeticCircuit colors
  let body := staircaseBody side cuts colorCircuit
  let px := (staircaseProbeOutputs cuts colorCircuit).map StencilPins.center
  let py := (staircaseProbeOutputs cuts colorCircuit).map StencilPins.right
  let mx := sortNetwork (body.length,px)
  let my := sortNetwork (mx.next,py)
  let out := my.next
  let finish := [Gate.mul (medianProbePin mx) 9,.add 13 out,.mul 7 (out+1),
    .mul (medianProbePin my) 9,.add 14 (out+3),.mul 7 (out+4)]
  let c := staircaseUpdateCircuit side cuts colorCircuit
  let weights := readWeight (evaluateWeights [] c.gates)
  let cap := probeArithmeticWeightLimit cuts.length
  have colorValid := BooleanArithmetic.arithmeticCircuit_valid colors valid
  have circuitValid := staircaseUpdateCircuit_valid side cuts colorCircuit positive colorValid width
  have stages : Weighted weights 0 (((body++mx.gates)++my.gates)++finish) := c.weighted circuitValid
  obtain ⟨before,after⟩ := stages.append
  obtain ⟨before,sortedY⟩ := before.append
  obtain ⟨initial,sortedX⟩ := before.append
  rw [Nat.zero_add] at sortedX
  rw [Nat.zero_add,List.length_append,← sortNetwork_next] at sortedY
  rw [Nat.zero_add,List.length_append,List.length_append,← sortNetwork_next,← sortNetwork_next] at after
  change Weighted weights out finish at after
  obtain ⟨bodyWeights,_,w7,_,w9⟩ := staircaseBodyWeights weights side cuts colors valid width initial
  change WordWeights weights 0 body.length cap at bodyWeights
  have readyX : ∀ i ∈ px, i < body.length := by
    intro i present
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp present
    exact (staircaseProbeOutputs_before side cuts colorCircuit p listed).2.1
  have readyY : ∀ i ∈ py, i < mx.next := by
    intro i present
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp present
    have early := (staircaseProbeOutputs_before side cuts colorCircuit p listed).2.2
    rw [sortNetwork_next]
    exact early.trans_le (Nat.le_add_right ..)
  have widthX : px.length = 5 := by simp only [px,List.length_map,staircaseProbeOutputs_length]
  have widthY : py.length = 5 := by simp only [py,List.length_map,staircaseProbeOutputs_length]
  have capPos : 1 ≤ cap := by dsimp only [cap,probeArithmeticWeightLimit]; omega
  obtain ⟨weightsX,medianX⟩ := sortedProbeWeights weights 3 body.length cap px widthX capPos readyX
    (fun j hi => by simpa only [Nat.zero_add] using bodyWeights j hi) sortedX
  change weights (medianProbePin mx) ≤ cap at medianX
  have nextX : mx.next = body.length+20 := by rw [sortNetwork_next,sortNetwork_gateCount,widthX]
  have nextY : my.next = mx.next+20 := by rw [sortNetwork_next,sortNetwork_gateCount,widthY]
  have throughX : WordWeights weights 0 mx.next cap := by
    rw [nextX]
    exact bodyWeights.append (by simpa only [Nat.zero_add] using weightsX)
  obtain ⟨weightsY,medianY⟩ := sortedProbeWeights weights 3 mx.next cap py widthY capPos readyY
    (fun j hi => by simpa only [Nat.zero_add] using throughX j hi) sortedY
  change weights (medianProbePin my) ≤ cap at medianY
  have throughY : WordWeights weights 0 my.next cap := by
    rw [nextY]
    exact throughX.append (by simpa only [Nat.zero_add] using weightsY)
  have lengthBody : 15 ≤ body.length := by rw [staircaseBody_length]; omega
  have initX : weights 13 ≤ cap := by
    simpa only [Nat.zero_add] using bodyWeights 13 (by omega)
  have initY : weights 14 ≤ cap := by
    simpa only [Nat.zero_add] using bodyWeights 14 (by omega)
  have vx : weights out = weights (medianProbePin mx)+weights 9 := after 0 (by change 0 < 6; decide)
  have sx : weights (out+1) = max (weights 13) (weights out) := after 1 (by change 1 < 6; decide)
  have dx : weights (out+2) = weights 7+weights (out+1) := after 2 (by change 2 < 6; decide)
  have vy : weights (out+3) = weights (medianProbePin my)+weights 9 := after 3 (by change 3 < 6; decide)
  have sy : weights (out+4) = max (weights 14) (weights (out+3)) := after 4 (by change 4 < 6; decide)
  have dy : weights (out+5) = weights 7+weights (out+4) := after 5 (by change 5 < 6; decide)
  have w0 : weights out ≤ cap+1 := by omega
  have w1 : weights (out+1) ≤ cap+1 := sx ▸ max_le (by omega) w0
  have w2 : weights (out+2) ≤ cap+2 := by omega
  have w3 : weights (out+3) ≤ cap+1 := by omega
  have w4 : weights (out+4) ≤ cap+1 := sy ▸ max_le (by omega) w3
  have w5 : weights (out+5) ≤ cap+2 := by omega
  have tail : WordWeights weights out 6 (cap+2) := by
    intro i inside
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [Nat.add_zero] using w0.trans (Nat.le_succ _)
    · exact w1.trans (Nat.le_succ _)
    · exact w2
    · exact w3.trans (Nat.le_succ _)
    · exact w4.trans (Nat.le_succ _)
    · exact w5
  have all := (throughY.mono (show cap ≤ cap+2 by omega)).append (by simpa only [Nat.zero_add] using tail)
  have length : c.gates.length = my.next+6 := by
    change (((body++mx.gates)++my.gates)++finish).length = _
    rw [List.length_append,List.length_append,List.length_append,← sortNetwork_next,← sortNetwork_next]
    rfl
  have large : 15+5*probeArithmeticWidth cuts.length colorCircuit.gates.length ≤ c.gates.length := by
    rw [← staircaseBody_length side cuts colorCircuit]
    change body.length ≤ c.gates.length
    rw [length,nextY,nextX]
    omega
  apply Circuit.checkWeights_evaluated c circuitValid
  intro i hi
  have bounded := all i (by rwa [← length])
  have ceiling := enoughWeightRoom c.gates.length cuts.length colorCircuit.gates.length large
  exact (by simpa only [Nat.zero_add] using bounded.trans ceiling :
    weights i ≤ (c.gates.length+1)*(c.gates.length+1))

theorem staircaseInstanceFromProbe_valid (x : EndOfPotentialLine.Instance) (colors : BooleanCircuit)
    (valid : colors.valid = true) (width : colors.inputWidth = 2*staircaseProbeWidth x) :
    (staircaseInstanceFromProbe (x,colors)).valid = true := by
  let side := staircaseBinarySide x
  let cuts := staircaseProbeCutsFor (staircaseCircuitWidths x)
  let circuit := BooleanArithmetic.arithmeticCircuit colors
  have pos : 0 < side := by dsimp only [side]; rw [staircaseBinarySide_eq]; exact staircaseSide_pos x
  have cutLen : cuts.length = staircaseProbeWidth x := by
    dsimp only [cuts]
    rw [staircaseProbeCutsFor_eq,probeCuts_length,staircaseCircuitWidths_length]
  have width' : colors.inputWidth = 2*cuts.length := cutLen.symm ▸ width
  have epsilon : (⟨1,4*staircaseStepDenominator side*staircaseHeightCap side⟩ : Rational).valid = true := by
    apply (Rational.valid_iff _).mpr
    constructor
    · unfold staircaseStepDenominator staircaseHeightCap
      positivity
    · simp
  have lipschitz : (⟨8*((side : ℤ)+1),1⟩ : Rational).valid = true := by
    exact (Rational.valid_iff _).mpr ⟨by change 0 < 1; decide,by simp⟩
  have data : (staircaseInstanceFromProbe (x,colors)).data.valid = true := by
    have pot := staircasePotentialCircuit_valid side cuts circuit pos (BooleanArithmetic.arithmeticCircuit_valid _ valid) width'
    have update := staircaseUpdateCircuit_valid side cuts circuit pos (BooleanArithmetic.arithmeticCircuit_valid _ valid) width'
    unfold staircaseInstanceFromProbe ContinuousLocalOpt.InstanceData.valid
    dsimp only
    have nonnegative : 0 ≤ 8*((side : ℤ)+1) := by positivity
    change ((staircasePotentialCircuit side cuts circuit).valid &&
      (staircaseUpdateCircuit side cuts circuit).valid && true && true && true && true &&
      (⟨1,4*staircaseStepDenominator side*staircaseHeightCap side⟩ : Rational).valid && true &&
      (⟨8*((side : ℤ)+1),1⟩ : Rational).valid && decide (0 ≤ 8*((side : ℤ)+1))) = true
    simp only [pot,update,epsilon,lipschitz,Bool.true_and,decide_eq_true nonnegative]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨data,staircasePotentialCircuit_weights side cuts colors pos valid width'⟩,
    staircaseUpdateCircuit_weights side cuts colors pos valid width'⟩

end TFNP.MeteredSubdivision
