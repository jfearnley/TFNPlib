import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeEvaluation
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitValidity

/-! # The potential and update circuits evaluate the normalized staircase -/

namespace TFNP.MeteredSubdivision

open RationalCircuit ContinuousLocalOpt

theorem staircasePotentialCircuit_evaluated (x : EndOfPotentialLine.Instance) (c : BooleanCircuit)
    (lookup : StencilLookup x c) (p : Point) (inside : InCube p) (ports values : Nat → ℚ)
    (xPort : ports 0 = p 0) (yPort : ports 1 = p 1)
    (evaluated : Evaluated ports values 0
      (staircasePotentialCircuit (staircaseSide x) (probeCuts (staircaseProbeWidth x))
        (BooleanArithmetic.arithmeticCircuit c)).gates) :
    let circuit := staircasePotentialCircuit (staircaseSide x) (probeCuts (staircaseProbeWidth x))
      (BooleanArithmetic.arithmeticCircuit c)
    values (circuit.outputs[0]?.getD 0) = normalizedStaircasePotential x p := by
  let side := staircaseSide x
  let path := staircasePicture x
  let cuts := probeCuts (staircaseProbeWidth x)
  let colors := BooleanArithmetic.arithmeticCircuit c
  let body := staircaseBody side cuts colors
  let pins := (staircaseProbeOutputs cuts colors).map StencilPins.left
  let median := sortNetwork (body.length,pins)
  let finish := [Gate.mul (medianProbePin median) 8,.sub 1 median.next]
  change Evaluated ports values 0 ((body++median.gates)++finish) at evaluated
  obtain ⟨before,after⟩ := evaluated.append
  obtain ⟨initial,sorted⟩ := before.append
  rw [Nat.zero_add] at sorted
  change Evaluated ports values body.length median.gates at sorted
  rw [Nat.zero_add,List.length_append,← sortNetwork_next] at after
  change Evaluated ports values median.next finish at after
  obtain ⟨constants,probes⟩ := initial.append
  obtain ⟨read,one,_,heightScale,_,_⟩ := staircaseConstants_evaluated ports values side constants
  rw [xPort,yPort] at read
  obtain ⟨good,majority,accurate⟩ := staircaseProbeBank_evaluated x c lookup p inside ports values read probes
  have pinValues : pins.map values = List.ofFn (fun i => values (staircaseProbeAt (staircaseProbeWidth x) colors i).left) := by
    simp only [pins,staircaseProbeOutputs_ofFn,probeCuts_length,List.map_ofFn,cuts]
    rfl
  have candidate := medianProbe_evaluated body.length pins _ pinValues sorted
    (staircaseHeight side path (side*p 0) (side*p 1)) good majority (fun i hit => (accurate i hit).1)
  change values (medianProbePin median) = _ at candidate
  have scaled : values median.next = values (medianProbePin median)*values 8 :=
    after 0 (by change 0 < 2; decide)
  have output : values (median.next+1) = values 1-values median.next := after 1 (by change 1 < 2; decide)
  change values (median.next+1) = 1-staircaseHeight side path (side*p 0) (side*p 1)/staircaseHeightLimit side
  rw [output,scaled,candidate,heightScale,one,mul_one_div]

theorem staircaseUpdateCircuit_evaluated (x : EndOfPotentialLine.Instance) (c : BooleanCircuit)
    (lookup : StencilLookup x c) (p : Point) (inside : InCube p) (ports values : Nat → ℚ)
    (xPort : ports 0 = p 0) (yPort : ports 1 = p 1) (zPort : ports 2 = p 2)
    (evaluated : Evaluated ports values 0
      (staircaseUpdateCircuit (staircaseSide x) (probeCuts (staircaseProbeWidth x))
        (BooleanArithmetic.arithmeticCircuit c)).gates) :
    let circuit := staircaseUpdateCircuit (staircaseSide x) (probeCuts (staircaseProbeWidth x))
      (BooleanArithmetic.arithmeticCircuit c)
    let side := staircaseSide x
    let path := staircasePicture x
    let px := (side : ℚ)*p 0
    let py := (side : ℚ)*p 1
    let d := staircaseVelocity path px py
    let δ := staircaseStepSize side
    values (circuit.outputs[0]?.getD 0) = (px+δ*d.1)/side ∧
      values (circuit.outputs[1]?.getD 0) = (py+δ*d.2)/side ∧ values (circuit.outputs[2]?.getD 0) = p 2 := by
  let side := staircaseSide x
  let path := staircasePicture x
  let cuts := probeCuts (staircaseProbeWidth x)
  let colors := BooleanArithmetic.arithmeticCircuit c
  let body := staircaseBody side cuts colors
  let pinsX := (staircaseProbeOutputs cuts colors).map StencilPins.center
  let pinsY := (staircaseProbeOutputs cuts colors).map StencilPins.right
  let mx := sortNetwork (body.length,pinsX)
  let my := sortNetwork (mx.next,pinsY)
  let out := my.next
  let finish := [Gate.mul (medianProbePin mx) 9,.add 13 out,.mul 7 (out+1),.mul (medianProbePin my) 9,
    .add 14 (out+3),.mul 7 (out+4)]
  change Evaluated ports values 0 (((body++mx.gates)++my.gates)++finish) at evaluated
  obtain ⟨before,after⟩ := evaluated.append
  obtain ⟨before,sortedY⟩ := before.append
  obtain ⟨initial,sortedX⟩ := before.append
  rw [Nat.zero_add] at sortedX
  change Evaluated ports values body.length mx.gates at sortedX
  rw [Nat.zero_add,List.length_append,← sortNetwork_next] at sortedY
  change Evaluated ports values mx.next my.gates at sortedY
  rw [Nat.zero_add,List.length_append,List.length_append,← sortNetwork_next,← sortNetwork_next] at after
  change Evaluated ports values out finish at after
  obtain ⟨constants,probes⟩ := initial.append
  obtain ⟨read,_,sideRecip,_,step,z⟩ := staircaseConstants_evaluated ports values side constants
  rw [xPort,yPort] at read
  obtain ⟨good,majority,accurate⟩ := staircaseProbeBank_evaluated x c lookup p inside ports values read probes
  have valuesX : pinsX.map values =
      List.ofFn (fun i => values (staircaseProbeAt (staircaseProbeWidth x) colors i).center) := by
    simp only [pinsX,staircaseProbeOutputs_ofFn,probeCuts_length,List.map_ofFn,cuts]
    rfl
  have valuesY : pinsY.map values =
      List.ofFn (fun i => values (staircaseProbeAt (staircaseProbeWidth x) colors i).right) := by
    simp only [pinsY,staircaseProbeOutputs_ofFn,probeCuts_length,List.map_ofFn,cuts]
    rfl
  let px := (side : ℚ)*p 0
  let py := (side : ℚ)*p 1
  let d := staircaseVelocity path px py
  have vx : values (medianProbePin mx) = d.1 :=
    medianProbe_evaluated body.length pinsX _ valuesX sortedX d.1 good majority (fun i hit => (accurate i hit).2.1)
  have vy : values (medianProbePin my) = d.2 :=
    medianProbe_evaluated mx.next pinsY _ valuesY sortedY d.2 good majority (fun i hit => (accurate i hit).2.2)
  have moveX : values out = values (medianProbePin mx)*values 9 := after 0 (by change 0 < 6; decide)
  have sumX : values (out+1) = values 13+values out := after 1 (by change 1 < 6; decide)
  have destX : values (out+2) = values 7*values (out+1) := after 2 (by change 2 < 6; decide)
  have moveY : values (out+3) = values (medianProbePin my)*values 9 := after 3 (by change 3 < 6; decide)
  have sumY : values (out+4) = values 14+values (out+3) := after 4 (by change 4 < 6; decide)
  have destY : values (out+5) = values 7*values (out+4) := after 5 (by change 5 < 6; decide)
  have xValue : values 13 = px := read.2.1
  have yValue : values 14 = py := read.2.2.1
  change values (out+2) = _ ∧ values (out+5) = _ ∧ values 12 = _
  rw [destX,sumX,moveX,destY,sumY,moveY,xValue,yValue,vx,vy,sideRecip,step,z,zPort]
  simp only [and_true,eq_self]
  change (1/(side : ℚ))*(px+d.1*staircaseStepSize side) = (px+staircaseStepSize side*d.1)/side ∧
    (1/(side : ℚ))*(py+d.2*staircaseStepSize side) = (py+staircaseStepSize side*d.2)/side
  exact ⟨by ring,by ring⟩

end TFNP.MeteredSubdivision
