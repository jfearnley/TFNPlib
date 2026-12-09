import TFNP.Reductions.ContinuousLocalOptToEndOfLine.TransitionProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # Synthesize successor and predecessor circuits for the continuous grid -/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow LinearFixpoint

def displacementWireAxes (d : InstanceData) : List Unit :=
  let w := displacementGridTicks d
  w ++ w ++ w ++ w ++ w ++ w ++ w

theorem displacementWireAxes_length (d : InstanceData) : (displacementWireAxes d).length = displacementWireWidth d := by
  simp only [displacementWireAxes,displacementWireWidth,displacementSlotWidth,List.length_append]
  omega

def displacementPrefix (d : InstanceData) (outgoing : Bool) : Bits :=
  [false] ++ InstanceData.binaryEncoding.encode d ++ [false,outgoing]

private theorem displacementInput_eq (d : InstanceData) (outgoing : Bool) (wires : Bits) :
    displacementStepInputEncoding.encode (d,outgoing,wires) = displacementPrefix d outgoing ++ encodeList encodeBool wires := by
  change constructor 0 (InstanceData.binaryEncoding.encode d ++
    (constructor 0 (encodeBool outgoing ++ (gridTransitionOutputEncoding.encode wires ++ [])) ++ [])) = _
  simp only [constructor,encodeNat_zero,displacementPrefix,encodeBool,gridTransitionOutputEncoding_agrees,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

def displacementInputAxes (d : InstanceData) : List Unit :=
  (displacementPrefix d false).map (fun _ => ()) ++
    (displacementWireAxes d).flatMap (fun _ => [(),(),(),()]) ++ [()]

private theorem displacementInputAxes_length (d : InstanceData) (outgoing : Bool) (wires : Bits)
    (width : wires.length = displacementWireWidth d) :
    (displacementInputAxes d).length = (displacementStepInputEncoding.encode (d,outgoing,wires)).length := by
  rw [displacementInput_eq,List.length_append,encodeBoolList_length]
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(),(),(),()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons x tail ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  simp only [displacementInputAxes,List.length_append,List.length_map,four,
    displacementWireAxes_length,width,displacementPrefix,List.length_cons,List.length_nil]
  omega

private noncomputable def displacementRawCertificate :
    @Certificate DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
      (fun _ => Raw.encoding) displacementStepProgram :=
  (Raw.deserializeBoolList gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees).comp
    displacementStepCertificate

private noncomputable def displacementWorkTapes : Nat :=
  @Certificate.workTapes DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate
private noncomputable def displacementStates : Nat :=
  @Certificate.states DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate
private noncomputable def displacementTime : PolynomialBound :=
  @Certificate.time DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate
private noncomputable def displacementSpace : PolynomialBound :=
  @Certificate.space DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate
private noncomputable def displacementMachine : MultiTapeTM displacementWorkTapes Bool (Fin displacementStates) :=
  @Certificate.machine DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate

private noncomputable def displacementCode : Code displacementWorkTapes (Fin displacementStates) :=
  machineCode displacementMachine

private noncomputable def displacementStatic : GridCircuitData :=
  ⟨[],[],[],List.replicate displacementStates (),List.replicate displacementWorkTapes (),
    displacementCode.entry.val,machineDispatch displacementCode⟩

private noncomputable def displacementCircuitData (d : InstanceData) : GridCircuitData :=
  completeGridCircuitData (displacementStatic,(InstanceData.binaryEncoding.encode d,displacementWireAxes d))

noncomputable def synthesizedDisplacement (d : InstanceData) : EndOfLine.Instance :=
  gridCircuitsWithClock (displacementCircuitData d,CircuitClock.ticks displacementTime (displacementInputAxes d))

private theorem displacementComputation (d : InstanceData) (outgoing : Bool) (input : Bits) :
    let stream := displacementStepInputEncoding.encode (d,outgoing,input)
    displacementMachine.ComputesInTimeAndSpace stream
      (displacementStepProgram (d,outgoing,input)) (displacementTime.eval stream.length) (displacementSpace.eval stream.length) :=
  @Certificate.correct DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
    (fun _ => Raw.encoding) displacementStepProgram displacementRawCertificate (d,outgoing,input)

attribute [local irreducible] displacementStates displacementWorkTapes displacementTime displacementSpace displacementMachine

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
theorem synthesizedDisplacement_circuit (x : Instance) (valid : x.valid = true)
    (outgoing : Bool) (input : Bits) (width : input.length = displacementWireWidth x.data) :
    let y := synthesizedDisplacement x.data
    let transition := if outgoing then y.successor else y.predecessor
    transition.valid = true ∧ transition.inputWidth = displacementWireWidth x.data ∧
      transition.outputWidth = displacementWireWidth x.data ∧ transition.eval input = displacementStep x.data input outgoing := by
  let d := x.data
  let clock := CircuitClock.ticks displacementTime (displacementInputAxes d)
  let output := displacementWireAxes d
  let shape : Shape := ⟨displacementInputAxes d,List.replicate displacementStates (),
    List.replicate displacementWorkTapes (),clock ++ output⟩
  let stream := displacementStepInputEncoding.encode (d,outgoing,input)
  let value := displacementStep d input outgoing
  let stepper := machineCircuit (shape,displacementCode.entry.val,machineDispatch displacementCode,output)
  have streamSize : stream.length = shape.input.length := (displacementInputAxes_length d outgoing input width).symm
  have outputSize : value.length = output.length :=
    (displacementStep_length d input outgoing).trans (width.trans (displacementWireAxes_length d).symm)
  have room : output.length ≤ shape.clock.length := by change output.length ≤ (clock++output).length; simp
  have positive : 0 < shape.clock.length := by
    apply Nat.lt_of_lt_of_le _ room
    change 0 < (displacementWireAxes d).length
    rw [displacementWireAxes_length]
    simp [displacementWireWidth,displacementSlotWidth,displacementGridTicks]
  have bound : displacementTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock++output).length
    rw [List.length_append,show clock.length = _ from CircuitClock.ticks_length ..,streamSize]
    exact Nat.le_add_right ..
  have actual := displacementComputation d outgoing input
  change displacementMachine.ComputesInTimeAndSpace stream _ (displacementTime.eval stream.length)
    (displacementSpace.eval stream.length) at actual
  have running : displacementCode.machine.ComputesInTimeAndSpace stream value shape.clock.length
      (displacementSpace.eval stream.length) := by
    rw [show displacementCode.machine = displacementMachine from machineCode_eq _]
    rw [displacementStepProgram_eq x valid] at actual
    exact ⟨actual.1,actual.2.1.mono bound,actual.2.2⟩
  have simulated := @shapeMachine displacementStates displacementWorkTapes shape displacementCode
    (List.length_replicate ..) (List.length_replicate ..) stream value streamSize output outputSize
    room positive (displacementSpace.eval stream.length) running
  let front := wireListFormat (output,displacementPrefix d outgoing)
  have formatted := wireListFormat_correct output (displacementPrefix d outgoing) input
    (width.trans (displacementWireAxes_length d).symm)
  have formula : front.eval input = stream := formatted.2.trans (displacementInput_eq d outgoing input).symm
  have connect : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front input,formula,simulated.2.1]
  have fitted : (if outgoing then (synthesizedDisplacement d).successor else (synthesizedDisplacement d).predecessor) =
      front.plug stepper := by cases outgoing <;> rfl
  change (if outgoing then (synthesizedDisplacement d).successor else (synthesizedDisplacement d).predecessor).valid = true ∧ _
  rw [fitted]
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connect,displacementWireAxes_length d,?_,?_⟩
  · calc
      (front.plug stepper).outputWidth = stepper.outputWidth := by simp [plug,BooleanCircuit.outputWidth]
      _ = displacementWireWidth d := simulated.2.2.1.trans ((displacementStep_length _ _ _).trans width)
  · rw [eval_plug _ _ _ formatted.1 simulated.1 connect,formula]
    exact simulated.2.2.2

theorem synthesizedDisplacement_valid (x : Instance) (valid : x.valid = true) :
    (synthesizedDisplacement x.data).valid = true := by
  let zero := List.replicate (displacementWireWidth x.data) false
  have width : zero.length = displacementWireWidth x.data := List.length_replicate ..
  obtain ⟨validNext,inNext,outNext,evNext⟩ := synthesizedDisplacement_circuit x valid true zero width
  obtain ⟨validPrev,inPrev,outPrev,evPrev⟩ := synthesizedDisplacement_circuit x valid false zero width
  have origin : (synthesizedDisplacement x.data).zero = zero := by
    change (synthesizedDisplacement x.data).successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const]
    exact congrArg (fun n => List.replicate n false) inNext
  obtain ⟨before,first⟩ := displacementStep_source x.data
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨validNext,inNext.trans outNext.symm⟩,⟨validPrev,inPrev.trans outPrev.symm⟩⟩,
    inNext.trans inPrev.symm⟩,?_⟩,?_⟩
  · rw [origin]
    exact evPrev.trans before
  · rw [origin]
    exact fun equal => first (evNext.symm.trans equal)

ptime_compile displacementWireAxes

private noncomputable def displacementSourceCertificate :
    @Certificate InstanceData (fun _ => GridSourceData) InstanceData.binaryEncoding
      (fun _ => gridSourceDataEncoding) (fun d => (InstanceData.binaryEncoding.encode d,displacementWireAxes d)) := by
  let literal := encodeAsBitListCertificate InstanceData.binaryEncoding gridTransitionOutputEncoding
    gridTransitionOutputEncoding_agrees
  let sourceFrame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro bytes axes
      change constructor 0 (gridTransitionOutputEncoding.encode bytes ++
        (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (sourceFrame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair literal displacementWireAxes_tm_certificate)

private noncomputable def displacementDataCertificate (fixed : GridCircuitData) :
    @Certificate InstanceData (fun _ => GridCircuitData) InstanceData.binaryEncoding
      (fun _ => gridCircuitDataEncoding)
      (fun d => completeGridCircuitData (fixed,(InstanceData.binaryEncoding.encode d,displacementWireAxes d))) := by
  let constant := constantCertificate InstanceData.binaryEncoding gridCircuitDataEncoding fixed
  let frame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro fixed sources
      change constructor 0 (gridCircuitDataEncoding.encode fixed ++
        (gridSourceDataEncoding.encode sources ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt completeGridCircuitData_tm_certificate).comp (PairCertificate.pair constant displacementSourceCertificate)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
noncomputable def synthesizedDisplacementCertificate :
    @Certificate InstanceData (fun _ => EndOfLine.Instance) InstanceData.binaryEncoding
      (fun _ => EndOfLine.Instance.binaryEncoding) synthesizedDisplacement :=
  (gridClockCertificate displacementTime).comp (displacementDataCertificate displacementStatic)

end TFNP.ContinuousLocalOpt
