import TFNP.Core.ConstantCertificate
import TFNP.Reductions.LinearFixpointToEndOfLine.GridCircuitBuilder
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface

/-! # Synthesize Boolean circuits for the two grid maps -/

namespace TFNP.LinearFixpoint

open RationalCircuit PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow

private theorem gridEncodingAxes_same (c : Circuit) (first second : Bool) :
    gridEncodedAxes (c,first) = gridEncodedAxes (c,second) := by
  unfold gridEncodedAxes gridPrefix
  simp only [List.map_append,List.map_cons,List.map_nil]

private noncomputable def gridWorkTapes : Nat :=
  @Certificate.workTapes GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate

private noncomputable def gridStates : Nat :=
  @Certificate.states GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate

private noncomputable def gridTime : PolynomialBound :=
  @Certificate.time GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate

private noncomputable def gridSpace : PolynomialBound :=
  @Certificate.space GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate

private noncomputable def gridMachine : MultiTapeTM gridWorkTapes Bool (Fin gridStates) :=
  @Certificate.machine GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate

noncomputable def gridCode :
    Code gridWorkTapes (Fin gridStates) :=
  machineCode gridMachine

noncomputable def gridCircuitData (c : Circuit) : GridCircuitData :=
  ⟨Circuit.binaryEncoding.encode c,gridWireAxes c,gridEncodedAxes (c,false),
    List.replicate gridStates (),List.replicate gridWorkTapes (),
    gridCode.entry.val,machineDispatch gridCode⟩

noncomputable def synthesizedGrid (c : Circuit) : EndOfLine.Instance :=
  gridCircuitsWithClock (gridCircuitData c,CircuitClock.ticks gridTime (gridEncodedAxes (c,false)))

theorem shapeMachine {n k : Nat} (s : Shape) (code : Code k (Fin n))
    (stateCount : s.states.length = n) (tapeCount : s.tapes.length = k)
    (input output : Bits) (inputWidth : input.length = s.input.length) (outputs : List Unit)
    (outputWidth : output.length = outputs.length)
    (fits : outputs.length ≤ s.clock.length) (positive : 0 < s.clock.length) (space : Nat)
    (runs : code.machine.ComputesInTimeAndSpace input output s.clock.length space) :
    (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).valid = true ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).inputWidth = input.length ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).outputWidth = output.length ∧
      (machineCircuit (s,code.entry.val,machineDispatch code,outputs)).eval input = output := by
  subst n
  subst k
  exact machineCircuit_correct s code input output inputWidth outputs outputWidth fits positive space runs

private theorem gridWireAxes_positive (c : Circuit) : 0 < (gridWireAxes c).length := by
  rw [gridWireAxes_length]
  unfold gridWireWidth gridSlotWidth
  positivity

private theorem gridComputation (c : Circuit) (outgoing : Bool) (input : Bits) :
    let stream := gridTransitionInputEncoding.encode (c,outgoing,input)
    gridMachine.ComputesInTimeAndSpace stream
      (gridTransitionBatchProgram (c,outgoing,input)) (gridTime.eval stream.length) (gridSpace.eval stream.length) :=
  @Certificate.correct GridTransitionInput (fun _ => Bits) gridTransitionInputEncoding
    (fun _ => Raw.encoding) gridTransitionBatchProgram gridRawMachineCertificate (c,outgoing,input)

attribute [local irreducible] gridStates gridWorkTapes gridTime gridSpace gridMachine

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
theorem synthesizedGrid_circuit (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (outgoing : Bool) (input : Bits) (width : input.length = gridWireWidth c) :
    let instanceData := synthesizedGrid c
    let transition := if outgoing then instanceData.successor else instanceData.predecessor
    transition.valid = true ∧ transition.inputWidth = gridWireWidth c ∧
      transition.outputWidth = gridWireWidth c ∧ transition.eval input = gridTransition c input outgoing := by
  let clock := CircuitClock.ticks gridTime (gridEncodedAxes (c,false))
  let shape : Shape :=
    ⟨gridEncodedAxes (c,false),List.replicate gridStates (),List.replicate gridWorkTapes (),clock ++ gridWireAxes c⟩
  let stream := gridTransitionInputEncoding.encode (c,outgoing,input)
  let value := gridTransition c input outgoing
  let output := gridWireAxes c
  let stepper := machineCircuit (shape,gridCode.entry.val,machineDispatch gridCode,output)
  have streamSize : stream.length = shape.input.length := by
    have h := gridEncodedAxes_length c outgoing input width
    rw [gridEncodingAxes_same c outgoing false] at h
    exact h.symm
  have outputSize : value.length = output.length :=
    (gridTransition_length c input outgoing).trans (width.trans (gridWireAxes_length c).symm)
  have room : output.length ≤ shape.clock.length := by
    change output.length ≤ (clock++output).length
    rw [List.length_append]
    omega
  have positive : 0 < shape.clock.length := (gridWireAxes_positive c).trans_le room
  have bound : gridTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock++output).length
    rw [List.length_append,show clock.length = _ from CircuitClock.ticks_length ..,streamSize]
    exact Nat.le_add_right ..
  have actual := gridComputation c outgoing input
  change gridMachine.ComputesInTimeAndSpace stream _ (gridTime.eval stream.length)
    (gridSpace.eval stream.length) at actual
  have machineEq : gridCode.machine = gridMachine := machineCode_eq _
  have outputEq : gridTransitionBatchProgram (c,outgoing,input) = value := gridTransitionBatchProgram_eq c valid linear outgoing input
  rw [outputEq] at actual
  have running : gridCode.machine.ComputesInTimeAndSpace stream value shape.clock.length
      (gridSpace.eval stream.length) := by
    rw [machineEq]
    exact ⟨actual.1,actual.2.1.mono bound,actual.2.2⟩
  have stateCount : shape.states.length = gridStates := @List.length_replicate Unit gridStates ()
  have tapeCount : shape.tapes.length = gridWorkTapes := @List.length_replicate Unit gridWorkTapes ()
  have simulated := @shapeMachine gridStates gridWorkTapes shape gridCode stateCount tapeCount
    stream value streamSize output outputSize room positive (gridSpace.eval stream.length) running
  have formatted := gridMachineInputCircuit_correct c outgoing input width
  let front := gridMachineInputCircuit (c,outgoing)
  have connect : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front input,formatted.2,simulated.2.1]
  have fitted : (if outgoing then (synthesizedGrid c).successor else (synthesizedGrid c).predecessor) =
      front.plug stepper := by cases outgoing <;> rfl
  change (if outgoing then (synthesizedGrid c).successor else (synthesizedGrid c).predecessor).valid = true ∧
    _ ∧ _ ∧ _
  rw [fitted]
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connect,gridWireAxes_length c,?_,?_⟩
  · calc
      (front.plug stepper).outputWidth = stepper.outputWidth := by simp [plug,BooleanCircuit.outputWidth]
      _ = gridWireWidth c := simulated.2.2.1.trans ((gridTransition_length _ _ _).trans width)
  · rw [eval_plug _ _ _ formatted.1 simulated.1 connect,formatted.2]
    exact simulated.2.2.2

theorem synthesizedGrid_valid (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (dimension : 0 < c.inputs.length) : (synthesizedGrid c).valid = true := by
  let zero := List.replicate (gridWireWidth c) false
  have width : zero.length = gridWireWidth c := List.length_replicate ..
  obtain ⟨validNext,inNext,outNext,evNext⟩ := synthesizedGrid_circuit c valid linear true zero width
  obtain ⟨validPrev,inPrev,outPrev,evPrev⟩ := synthesizedGrid_circuit c valid linear false zero width
  have origin : (synthesizedGrid c).zero = zero := by
    change (synthesizedGrid c).successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const]
    exact congrArg (fun n => List.replicate n false) inNext
  obtain ⟨before,first⟩ := gridTransition_source c dimension
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨validNext,inNext.trans outNext.symm⟩,⟨validPrev,inPrev.trans outPrev.symm⟩⟩,
    inNext.trans inPrev.symm⟩,?_⟩,?_⟩
  · rw [origin]
    exact evPrev.trans before
  · rw [origin]
    exact fun equal => first (evNext.symm.trans equal)

private noncomputable def gridStatic : GridCircuitData :=
  ⟨[],[],[],List.replicate gridStates (),
    List.replicate gridWorkTapes (),gridCode.entry.val,machineDispatch gridCode⟩

private noncomputable def gridSourceCertificate :
    @Certificate Circuit (fun _ => GridSourceData) Circuit.binaryEncoding
      (fun _ => gridSourceDataEncoding) (fun c => (Circuit.binaryEncoding.encode c,gridWireAxes c)) := by
  let literal := encodeAsBitListCertificate Circuit.binaryEncoding gridTransitionOutputEncoding
    gridTransitionOutputEncoding_agrees
  let sourceFrame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro c axes
      change constructor 0 (gridTransitionOutputEncoding.encode c ++
        (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (sourceFrame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair literal gridWireAxes_tm_certificate)

private noncomputable def gridDataCertificate (fixedData : GridCircuitData) :
    @Certificate Circuit (fun _ => GridCircuitData) Circuit.binaryEncoding
      (fun _ => gridCircuitDataEncoding)
      (fun c => completeGridCircuitData (fixedData,(Circuit.binaryEncoding.encode c,gridWireAxes c))) := by
  let constant := constantCertificate Circuit.binaryEncoding gridCircuitDataEncoding fixedData
  let dataFrame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro fixed sources
      change constructor 0 (gridCircuitDataEncoding.encode fixed ++
        (gridSourceDataEncoding.encode sources ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (dataFrame.adapt completeGridCircuitData_tm_certificate).comp (PairCertificate.pair constant gridSourceCertificate)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
noncomputable def gridClockCertificate (time : PolynomialBound)
    :
    @Certificate GridCircuitData (fun _ => EndOfLine.Instance) gridCircuitDataEncoding
      (fun _ => EndOfLine.Instance.binaryEncoding)
      (fun data => gridCircuitsWithClock (data,CircuitClock.ticks time data.inputAxes)) := by
  let clock : @Certificate GridCircuitData (fun _ => List Unit) gridCircuitDataEncoding
      (fun _ => CircuitClock.axisEncoding) (fun data => CircuitClock.ticks time data.inputAxes) :=
    (CircuitClock.ticksCertificate time).comp circuitClockAxes_tm_certificate
  let clockFrame : PairInput gridCircuitDataEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridClockFrameEncoding (by
      intro machine ticks
      change constructor 0 (gridCircuitDataEncoding.encode machine ++
        (CircuitClock.axisEncoding.encode ticks ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let generator : @Certificate (GridCircuitData × List Unit) (fun _ => EndOfLine.Instance)
      (pairEncoding gridCircuitDataEncoding CircuitClock.axisEncoding)
      (fun _ => EndOfLine.Instance.binaryEncoding) gridCircuitsWithClock :=
    clockFrame.adapt gridCircuitsWithClock_tm_certificate
  exact generator.comp (PairCertificate.pair (Certificate.identity gridCircuitDataEncoding) clock)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
noncomputable def synthesizedGridCertificate :
    @Certificate Circuit (fun _ => EndOfLine.Instance) Circuit.binaryEncoding
      (fun _ => EndOfLine.Instance.binaryEncoding) synthesizedGrid :=
  (gridClockCertificate gridTime).comp (gridDataCertificate gridStatic)

end TFNP.LinearFixpoint
