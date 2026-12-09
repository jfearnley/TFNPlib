import TFNP.Reductions.ContinuousLocalOptToLocalOpt.LocalPrograms
import TFNP.Reductions.LinearFixpointToEndOfLine.GridCircuitBuilder
import TFNP.Data.Circuit.ClockTicks

/-! # Assemble the next and cost circuits of the rounded local search -/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow
open LinearFixpoint (GridCircuitData GridSourceData gridCircuitsWithClock completeGridCircuitData circuitClockAxes)

def localPrefix (data : InstanceData) (cost : Bool) : Bits :=
  [false] ++ InstanceData.binaryEncoding.encode data ++ [false,cost]

def localEncodedAxes (data : InstanceData) : List Unit :=
  (localPrefix data false).map (fun _ => ()) ++ (discreteVertexAxes data).flatMap (fun _ => [(),(),(),()]) ++ [()]

theorem localMachineInput_eq (data : InstanceData) (cost : Bool) (wires : Bits) :
    localProgramInputEncoding.encode (data,cost,wires) = localPrefix data cost ++ encodeList encodeBool wires := by
  change constructor 0 (InstanceData.binaryEncoding.encode data ++
    (constructor 0 (encodeBool cost ++ (vertexEncoding.encode wires ++ [])) ++ [])) = _
  simp only [constructor,encodeNat_zero,localPrefix,encodeBool,vertex_encode,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

theorem localEncodedAxes_length (data : InstanceData) (cost : Bool) (wires : Bits)
    (width : wires.length = (discreteVertexAxes data).length) :
    (localEncodedAxes data).length = (localProgramInputEncoding.encode (data,cost,wires)).length := by
  rw [localMachineInput_eq,List.length_append,encodeBoolList_length]
  simp [localEncodedAxes,localPrefix,List.length_flatMap,width]
  omega

private noncomputable def localRawMachineCertificate :
    @Certificate LocalProgramInput (fun _ => Bits) localProgramInputEncoding (fun _ => Raw.encoding) localProgram :=
  (Raw.deserializeBoolList vertexEncoding vertex_encode).comp localProgramCertificate

private noncomputable def localTapes : Nat :=
  @Certificate.workTapes LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate

private noncomputable def localStates : Nat :=
  @Certificate.states LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate

private noncomputable def localTime : PolynomialBound :=
  @Certificate.time LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate

private noncomputable def localSpace : PolynomialBound :=
  @Certificate.space LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate

private noncomputable def localMachine : MultiTapeTM localTapes Bool (Fin localStates) :=
  @Certificate.machine LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate

private noncomputable def localCode : Code localTapes (Fin localStates) :=
  machineCode localMachine

private theorem localComputation (data : InstanceData) (cost : Bool) (input : Bits) :
    let stream := localProgramInputEncoding.encode (data,cost,input)
    localMachine.ComputesInTimeAndSpace stream
      (localProgram (data,cost,input)) (localTime.eval stream.length) (localSpace.eval stream.length) :=
  @Certificate.correct LocalProgramInput (fun _ => Bits) localProgramInputEncoding
    (fun _ => Raw.encoding) localProgram localRawMachineCertificate (data,cost,input)

attribute [local irreducible] localStates localTapes localTime localSpace localMachine

private noncomputable def localCircuitData (data : InstanceData) : GridCircuitData :=
  ⟨InstanceData.binaryEncoding.encode data,discreteVertexAxes data,localEncodedAxes data,
    List.replicate localStates (),List.replicate localTapes (),localCode.entry.val,machineDispatch localCode⟩

def convertLocalOpt (data : EndOfLine.Instance) : LocalOpt.Instance :=
  ⟨data.predecessor,data.successor⟩

noncomputable def synthesizedLocalOpt (data : InstanceData) : LocalOpt.Instance :=
  convertLocalOpt (gridCircuitsWithClock
    (localCircuitData data,CircuitClock.ticks localTime (localEncodedAxes data)))

private theorem stateShapeMachine {n k : Nat} (s : Shape) (code : Code k (Fin n))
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

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
theorem synthesizedLocalOpt_eval (d : InstanceData) (cost : Bool) (input : Bits)
    (width : input.length = (discreteVertexAxes d).length) :
    let c := if cost then (synthesizedLocalOpt d).cost else (synthesizedLocalOpt d).next
    c.valid = true ∧ c.inputWidth = (discreteVertexAxes d).length ∧
      c.outputWidth = (discreteVertexAxes d).length ∧ c.eval input = localProgram (d,cost,input) := by
  let clock := CircuitClock.ticks localTime (localEncodedAxes d)
  let axes := discreteVertexAxes d
  let shape : Shape :=
    ⟨localEncodedAxes d,List.replicate localStates (),List.replicate localTapes (),clock ++ axes⟩
  let stream := localProgramInputEncoding.encode (d,cost,input)
  let value := localProgram (d,cost,input)
  let stepper := machineCircuit (shape,localCode.entry.val,machineDispatch localCode,axes)
  have streamSize : stream.length = shape.input.length := (localEncodedAxes_length d cost input width).symm
  have outputSize : value.length = axes.length := localProgram_length _
  have room : axes.length ≤ shape.clock.length := by simp [shape]
  have positive : 0 < shape.clock.length := by
    refine Nat.lt_of_lt_of_le ?_ room
    simp [axes,discreteVertexAxes,coordinateTicks]
  have bound : localTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock++axes).length
    rw [List.length_append,show clock.length = _ from CircuitClock.ticks_length ..,streamSize]
    exact Nat.le_add_right ..
  have actual := localComputation d cost input
  have machineEq : localCode.machine = localMachine := machineCode_eq _
  have running : localCode.machine.ComputesInTimeAndSpace stream value shape.clock.length
      (localSpace.eval stream.length) := by
    rw [machineEq]
    exact ⟨actual.1,actual.2.1.mono bound,actual.2.2⟩
  have stateCount : shape.states.length = localStates := @List.length_replicate Unit localStates ()
  have tapeCount : shape.tapes.length = localTapes := @List.length_replicate Unit localTapes ()
  have simulated := @stateShapeMachine localStates localTapes shape localCode stateCount tapeCount
    stream value streamSize axes outputSize room positive (localSpace.eval stream.length) running
  let front := wireListFormat (axes,localPrefix d cost)
  have formatted := wireListFormat_correct axes (localPrefix d cost) input width
  have encode : front.eval input = stream := formatted.2.trans (localMachineInput_eq d cost input).symm
  have connect : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front input,encode,simulated.2.1]
  have fitted : (if cost then (synthesizedLocalOpt d).cost else (synthesizedLocalOpt d).next) =
      front.plug stepper := by cases cost <;> rfl
  change (if cost then (synthesizedLocalOpt d).cost else (synthesizedLocalOpt d).next).valid = true ∧ _
  rw [fitted]
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connect,rfl,?_,?_⟩
  · calc
      (front.plug stepper).outputWidth = stepper.outputWidth := by simp [plug,BooleanCircuit.outputWidth]
      _ = _ := simulated.2.2.1.trans outputSize
  · rw [eval_plug _ _ _ formatted.1 simulated.1 connect,encode]
    exact simulated.2.2.2

theorem synthesizedLocalOpt_valid (d : InstanceData) : (synthesizedLocalOpt d).valid = true := by
  let seed := List.replicate (discreteVertexAxes d).length false
  have w : seed.length = (discreteVertexAxes d).length := List.length_replicate
  obtain ⟨nextValid,inNext,outNext,_⟩ := synthesizedLocalOpt_eval d false seed w
  obtain ⟨costValid,inCost,_,_⟩ := synthesizedLocalOpt_eval d true seed w
  simp only [LocalOpt.Instance.valid,validSelfMap,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨nextValid,inNext.trans outNext.symm⟩,costValid⟩,inCost.trans inNext.symm⟩

ptime_compile convertLocalOpt

open LinearFixpoint (gridCircuitDataEncoding gridSourceDataEncoding gridCircuitSourceFrameEncoding
  gridClockFrameEncoding completeGridCircuitData_tm_certificate gridCircuitsWithClock_tm_certificate
  circuitClockAxes_tm_certificate)

private noncomputable def localStatic : GridCircuitData :=
  ⟨[],[],[],List.replicate localStates (),List.replicate localTapes (),localCode.entry.val,machineDispatch localCode⟩

private noncomputable def localSourceCertificate :
    @Certificate InstanceData (fun _ => GridSourceData) InstanceData.binaryEncoding
      (fun _ => gridSourceDataEncoding)
      (fun data => (InstanceData.binaryEncoding.encode data,discreteVertexAxes data)) := by
  let encoded := encodeAsBitListCertificate InstanceData.binaryEncoding vertexEncoding vertex_encode
  let frame : PairInput vertexEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro circuit axes
      change constructor 0 (vertexEncoding.encode circuit ++ (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair encoded discreteVertexAxes_tm_certificate)

private noncomputable def localDataCertificate (fixed : GridCircuitData) :
    @Certificate InstanceData (fun _ => GridCircuitData) InstanceData.binaryEncoding
      (fun _ => gridCircuitDataEncoding)
      (fun d => completeGridCircuitData (fixed,(InstanceData.binaryEncoding.encode d,discreteVertexAxes d))) := by
  let makeFixed : @Certificate InstanceData (fun _ => GridCircuitData) InstanceData.binaryEncoding
      (fun _ => gridCircuitDataEncoding) (fun _ => fixed) :=
    retypeCertificate (Raw.constant (gridCircuitDataEncoding.encode fixed)) InstanceData.binaryEncoding.encode
      (fun _ => fixed) (fun _ => rfl) (fun _ => rfl)
  let frame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro constant inputs
      change constructor 0 (gridCircuitDataEncoding.encode constant ++ (gridSourceDataEncoding.encode inputs ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt completeGridCircuitData_tm_certificate).comp
    (PairCertificate.pair makeFixed localSourceCertificate)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private noncomputable def localClockCertificate (time : PolynomialBound) :
    @Certificate GridCircuitData (fun _ => EndOfLine.Instance) gridCircuitDataEncoding
      (fun _ => EndOfLine.Instance.binaryEncoding)
      (fun data => gridCircuitsWithClock (data,CircuitClock.ticks time data.inputAxes)) := by
  let clock : @Certificate GridCircuitData (fun _ => List Unit) gridCircuitDataEncoding
      (fun _ => CircuitClock.axisEncoding) (fun data => CircuitClock.ticks time data.inputAxes) :=
    (CircuitClock.ticksCertificate time).comp circuitClockAxes_tm_certificate
  let frame : PairInput gridCircuitDataEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridClockFrameEncoding (by
      intro machine ticks
      change constructor 0 (gridCircuitDataEncoding.encode machine ++ (CircuitClock.axisEncoding.encode ticks ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let generator : @Certificate (GridCircuitData × List Unit) (fun _ => EndOfLine.Instance)
      (pairEncoding gridCircuitDataEncoding CircuitClock.axisEncoding)
      (fun _ => EndOfLine.Instance.binaryEncoding) gridCircuitsWithClock :=
    frame.adapt gridCircuitsWithClock_tm_certificate
  exact generator.comp (PairCertificate.pair (Certificate.identity gridCircuitDataEncoding) clock)

noncomputable def synthesizedLocalOptCertificate :
    @Certificate InstanceData (fun _ => LocalOpt.Instance) InstanceData.binaryEncoding
      (fun _ => LocalOpt.Instance.binaryEncoding) synthesizedLocalOpt :=
  convertLocalOpt_tm_certificate.comp ((localClockCertificate localTime).comp (localDataCertificate localStatic))

end TFNP.ContinuousLocalOpt
