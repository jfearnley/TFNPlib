import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticValidity
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitProgram

/-! # Validity and output wiring of the continuous staircase circuits -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

theorem staircaseProbeBank_length (cuts : List Nat) (colors : Circuit) :
    (staircaseProbeBank cuts colors).length = 5*probeArithmeticWidth cuts.length colors.gates.length := by
  let width := probeArithmeticWidth cuts.length colors.gates.length
  have stages (indices : List Nat) : (indices.flatMap fun i =>
      probeArithmeticGates staircaseInputRails (15+width*i) i cuts colors).length = width*indices.length := by
    induction indices with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,probeArithmeticGates_length,ih,Nat.mul_succ,width,
        Nat.add_comm]
  rw [staircaseProbeBank,show _ = width*(List.range 5).length from stages _,List.length_range,Nat.mul_comm]

theorem staircaseBody_length (side : Nat) (cuts : List Nat) (colors : Circuit) :
    (staircaseBody side cuts colors).length = 15+5*probeArithmeticWidth cuts.length colors.gates.length := by
  unfold staircaseBody
  rw [List.length_append,staircaseProbeBank_length]
  rfl

theorem staircaseProbeOutputs_length (cuts : List Nat) (colors : Circuit) :
    (staircaseProbeOutputs cuts colors).length = 5 := by simp only [staircaseProbeOutputs,List.length_map,List.length_range]

theorem staircaseProbeOutputs_before (side : Nat) (cuts : List Nat) (colors : Circuit) :
    ∀ pins ∈ staircaseProbeOutputs cuts colors, pins.Before (staircaseBody side cuts colors).length := by
  let width := probeArithmeticWidth cuts.length colors.gates.length
  rintro pins present
  obtain ⟨i,listed,rfl⟩ := List.mem_map.mp present
  have hi := List.mem_range.mp listed
  have localBound := probeArithmeticOutputs_before (15+width*i) cuts.length colors.gates.length
  have fit : 15+width*i+width ≤ (staircaseBody side cuts colors).length := by
    rw [staircaseBody_length]
    have cap := Nat.mul_le_mul_left width hi
    rw [Nat.mul_succ,Nat.mul_comm width 5] at cap
    omega
  exact ⟨localBound.1.trans_le fit,localBound.2.1.trans_le fit,localBound.2.2.trans_le fit⟩

private theorem staircaseConstants_valid (side : Nat) (positive : 0 < side) :
    validGates 3 0 (staircaseConstants side) = true := by
  have whole (n : ℤ) : (⟨n,1⟩ : Rational).valid = true :=
    (Rational.valid_iff _).mpr ⟨by change 0 < 1; decide,by simp⟩
  have inv (n : Nat) (pos : 0 < n) : (⟨1,n⟩ : Rational).valid = true :=
    (Rational.valid_iff _).mpr ⟨pos,by simp⟩
  have hPos : 0 < staircaseHeightCap side := by unfold staircaseHeightCap; omega
  have step : 0 < staircaseStepDenominator side := by unfold staircaseStepDenominator; omega
  simp only [staircaseConstants,validGates,Gate.ready,whole,inv 32 (by decide),inv side positive,inv _ hPos,inv _ step,
    Rational.zero,Rational.one]
  decide +kernel

theorem staircaseBody_valid (side : Nat) (cuts : List Nat) (colors : Circuit) (positive : 0 < side)
    (valid : colors.valid = true) (widthIn : colors.inputs.length = 2*cuts.length) :
    validGates 3 0 (staircaseBody side cuts colors) = true := by
  have railReady : staircaseInputRails.Before 15 := by
    change (0 < 15 ∧ 1 < 15 ∧ 3 < 15 ∧ 4 < 15) ∧ 13 < 15 ∧ 14 < 15 ∧ 2 < 15 ∧ 6 < 15
    decide
  unfold staircaseBody staircaseProbeBank
  rw [validGates_append,staircaseConstants_valid side positive,List.range_eq_range',Bool.true_and]
  change validGates 3 15 _ = true
  let width := probeArithmeticWidth cuts.length colors.gates.length
  have each (i : Nat) (_ : i ∈ List.range' 0 5) :
      validGates 3 (15+width*i) (probeArithmeticGates staircaseInputRails (15+width*i) i cuts colors) = true := by
    have good : staircaseInputRails.Before (15+width*i) := by
      unfold ProbeArithmeticInputs.Before ProbeRails.Before at railReady ⊢
      have more : 15 ≤ 15+width*i := Nat.le_add_right ..
      omega
    exact probeArithmeticGates_valid staircaseInputRails 3 _ i cuts colors good valid widthIn
  simpa only [Nat.mul_zero,Nat.add_zero] using
    validGates_rangeBlocks (base := 15) (stride := width) (first := 0) (fun _ => probeArithmeticGates_length ..) each

theorem staircasePotentialCircuit_valid (side : Nat) (cuts : List Nat) (colors : Circuit) (positive : 0 < side)
    (valid : colors.valid = true) (widthIn : colors.inputs.length = 2*cuts.length) :
    (staircasePotentialCircuit side cuts colors).valid = true := by
  let body := staircaseBody side cuts colors
  let pins := (staircaseProbeOutputs cuts colors).map StencilPins.left
  let median := sortNetwork (body.length,pins)
  have pinsReady : ∀ i ∈ pins, i < body.length := by
    rintro _ membership
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp membership
    exact (staircaseProbeOutputs_before side cuts colors p inside).1
  have shape := sortNetwork_wiring 3 body.length pins pinsReady
  have room : 15 ≤ body.length := by rw [staircaseBody_length]; omega
  have next : median.next = body.length+median.gates.length := sortNetwork_next ..
  have earlier : 8 < median.next := by omega
  have pick : medianProbePin median < median.next := by
    have five : pins.length = 5 := by simp only [pins,List.length_map,staircaseProbeOutputs_length]
    have size : median.gates.length = 20 := by rw [sortNetwork_gateCount,five]
    have bound := medianProbePin_bound 3 _ _ five pinsReady
    rwa [next,size]
  have final : validGates 3 median.next [.mul (medianProbePin median) 8,.sub 1 median.next] = true := by
    simp only [validGates,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.and_true]
    omega
  let finish := [Gate.mul (medianProbePin median) 8,.sub 1 median.next]
  have first : validGates 3 0 (body++median.gates) = true := by
    rw [validGates_append,Nat.zero_add,staircaseBody_valid side cuts colors positive valid widthIn,shape.valid]
    rfl
  change (validGates 3 0 (body++median.gates++finish) &&
    [median.next+1].all (fun pin => pin < (body++median.gates++finish).length)) = true
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [validGates_append,Nat.zero_add,first,List.length_append,← next,final]
    rfl
  · apply decide_eq_true
    rw [List.length_append,List.length_append,← next]
    exact Nat.lt_succ_self _

theorem staircaseUpdateCircuit_valid (side : Nat) (cuts : List Nat) (colors : Circuit) (positive : 0 < side)
    (valid : colors.valid = true) (widthIn : colors.inputs.length = 2*cuts.length) :
    (staircaseUpdateCircuit side cuts colors).valid = true := by
  let body := staircaseBody side cuts colors
  let px := (staircaseProbeOutputs cuts colors).map StencilPins.center
  let py := (staircaseProbeOutputs cuts colors).map StencilPins.right
  let mx := sortNetwork (body.length,px)
  let my := sortNetwork (mx.next,py)
  have firstReady : ∀ i ∈ px, i < body.length := by
    rintro _ inside
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp inside
    exact (staircaseProbeOutputs_before side cuts colors p used).2.1
  have secondReady : ∀ i ∈ py, i < mx.next := by
    rintro _ inside
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp inside
    have bound := (staircaseProbeOutputs_before side cuts colors p used).2.2
    rw [sortNetwork_next]
    exact bound.trans_le (Nat.le_add_right ..)
  have first := sortNetwork_wiring 3 body.length px firstReady
  have second := sortNetwork_wiring 3 mx.next py secondReady
  have lengthX : px.length = 5 := by simp only [px,List.length_map,staircaseProbeOutputs_length]
  have lengthY : py.length = 5 := by simp only [py,List.length_map,staircaseProbeOutputs_length]
  have sizeX : mx.gates.length = 20 := by rw [sortNetwork_gateCount,lengthX]
  have sizeY : my.gates.length = 20 := by rw [sortNetwork_gateCount,lengthY]
  have nextX : mx.next = body.length+mx.gates.length := sortNetwork_next ..
  have nextY : my.next = mx.next+my.gates.length := sortNetwork_next ..
  have pickX : medianProbePin mx < my.next := by
    have earlier := medianProbePin_bound 3 _ _ lengthX firstReady
    rw [nextY,sizeY,nextX,sizeX]
    exact earlier.trans (by omega)
  have pickY : medianProbePin my < my.next := by
    rw [nextY,sizeY]
    exact medianProbePin_bound 3 _ _ lengthY secondReady
  have room : 15 ≤ my.next := by rw [nextY,nextX,staircaseBody_length]; omega
  let finish := [Gate.mul (medianProbePin mx) 9,.add 13 my.next,.mul 7 (my.next+1),
      .mul (medianProbePin my) 9,.add 14 (my.next+3),.mul 7 (my.next+4)]
  have final : validGates 3 my.next finish = true := by
    simp only [finish,validGates,Gate.ready,Bool.and_eq_true_iff,Bool.and_true,decide_eq_true_eq]
    omega
  change (validGates 3 0 (body++mx.gates++my.gates++finish) &&
    [my.next+2,my.next+5,12].all (fun pin => pin < (body++mx.gates++my.gates++finish).length)) = true
  have withX : validGates 3 0 (body++mx.gates) = true := by
    rw [validGates_append,Nat.zero_add,staircaseBody_valid side cuts colors positive valid widthIn,first.valid]
    rfl
  have withY : validGates 3 0 (body++mx.gates++my.gates) = true := by
    rw [validGates_append,Nat.zero_add,withX,List.length_append,← nextX,second.valid]
    rfl
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [validGates_append,Nat.zero_add,withY,List.length_append,List.length_append,← nextX,← nextY,final]
    rfl
  · simp only [List.length_append,← nextX,← nextY,finish,List.length_cons,List.length_nil,List.all_cons,
      List.all_nil,Bool.and_eq_true_iff,Bool.and_true,decide_eq_true_eq]
    omega

end TFNP.MeteredSubdivision
