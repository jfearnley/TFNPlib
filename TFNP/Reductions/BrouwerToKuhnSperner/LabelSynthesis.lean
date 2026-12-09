import TFNP.Reductions.BrouwerToKuhnSperner.LabelProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeBuilder
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # Synthesize a Boolean circuit for a nonlinear displacement label -/

namespace TFNP.Brouwer

open Kuhn LinearFixpoint MeteredSubdivision PTime PTime.Encoding PTime.TM PTime.TM.Runtime
open Turing BooleanCircuit MachineWindow

private def header (x : Instance) : Bits := prependStaircaseHeader (Instance.binaryEncoding.encode x)

private theorem labelInput_eq (x : Instance) (w : Bits) :
    labelInputEncoding.encode (x,w) = header x ++ encodeList encodeBool w := by
  change constructor 0 (Instance.binaryEncoding.encode x ++ (gridTransitionOutputEncoding.encode w ++ [])) = _
  simp only [constructor, encodeNat_zero, header, prependStaircaseHeader, gridTransitionOutputEncoding_agrees,
    List.append_nil, List.cons_append, List.nil_append]

private noncomputable def tapes : Nat :=
  @Certificate.workTapes LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate
private noncomputable def states : Nat :=
  @Certificate.states LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate
private noncomputable def time : PolynomialBound :=
  @Certificate.time LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate
private noncomputable def space : PolynomialBound :=
  @Certificate.space LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate
private noncomputable def machine : MultiTapeTM tapes Bool (Fin states) :=
  @Certificate.machine LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate
private noncomputable def code : Code tapes (Fin states) := machineCode machine

private noncomputable def static : GridCircuitData :=
  ⟨[], [], [], List.replicate states (), List.replicate tapes (), code.entry.val, machineDispatch code⟩

private noncomputable def circuitData (x : Instance) : GridCircuitData :=
  completeStaircaseProbeData (static, header x, labelAxes x)

abbrev LabelWiring := GridCircuitData × List Unit

def colorCircuitWithClock (input : LabelWiring × List Unit) : BooleanCircuit :=
  let ((data, output), ticks) := input
  let shape : Shape := ⟨data.inputAxes, data.states, data.tapes, ticks ++ output⟩
  (wireListFormat (data.wireAxes, data.encodedCircuit)).plug
    (machineCircuit (shape, data.entry, data.dispatch, output))

private def attachLabel (input : Instance × BooleanCircuit) : KuhnSperner.Instance :=
  let (x, c) := input
  ⟨x.circuit.inputs, x.gridSide, c⟩

noncomputable def labelCircuit (x : Instance) : BooleanCircuit :=
  let data := circuitData x
  colorCircuitWithClock ((data, labelOutputAxes x), CircuitClock.ticks time data.inputAxes)

noncomputable def spernerInstance (x : Instance) : KuhnSperner.Instance := attachLabel (x,labelCircuit x)

private theorem computation (x : Instance) (w : Bits) :
    let stream := labelInputEncoding.encode (x,w)
    machine.ComputesInTimeAndSpace stream (runLabel (x,w)) (time.eval stream.length) (space.eval stream.length) :=
  @Certificate.correct LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel rawLabelCertificate (x,w)

private theorem dataStates (x : Instance) : (circuitData x).states = List.replicate states () := rfl
private theorem dataTapes (x : Instance) : (circuitData x).tapes = List.replicate tapes () := rfl
private theorem dataEntry (x : Instance) : (circuitData x).entry = code.entry.val := rfl
private theorem dataDispatch (x : Instance) : (circuitData x).dispatch = machineDispatch code := rfl

attribute [local irreducible] rawLabelCertificate static time space tapes states machine

set_option maxHeartbeats 1600000 in
theorem labelCircuit_correct (x : Instance) (w : Bits) (width : w.length = (labelAxes x).length) :
    (labelCircuit x).valid = true ∧ (labelCircuit x).inputWidth = (labelAxes x).length ∧
      (labelCircuit x).eval w = runLabel (x,w) := by
  let data := circuitData x
  let ticks := CircuitClock.ticks time data.inputAxes
  let output := labelOutputAxes x
  let shape : Shape := ⟨data.inputAxes, data.states, data.tapes, ticks ++ output⟩
  let stream := labelInputEncoding.encode (x,w)
  let result := runLabel (x,w)
  let stepper := machineCircuit (shape,data.entry,data.dispatch,output)
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(),(),(),()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons _ rest ih => simp [ih, Nat.mul_succ]
  have streamWidth : stream.length = shape.input.length := by
    change (labelInputEncoding.encode (x,w)).length = data.inputAxes.length
    rw [labelInput_eq]
    simp only [data,circuitData,completeStaircaseProbeData,List.length_append,List.length_map,List.length_cons,
      List.length_nil,four,encodeBoolList_length,width]
    omega
  have room : output.length ≤ shape.clock.length := by
    change _ ≤ (ticks ++ output).length
    simp
  have active : 0 < shape.clock.length := (show 0 < output.length by simp [output,labelOutputAxes]).trans_le room
  have enough : time.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (ticks ++ output).length
    rw [List.length_append, show ticks.length = _ from CircuitClock.ticks_length ..,
      show data.inputAxes.length = stream.length from streamWidth.symm]
    exact Nat.le_add_right ..
  have runs : code.machine.ComputesInTimeAndSpace stream result shape.clock.length (space.eval stream.length) := by
    rw [show code.machine = machine from machineCode_eq _]
    obtain ⟨terminal,cost,used⟩ := computation x w
    exact ⟨terminal,cost.mono enough,used⟩
  have countStates : shape.states.length = states := by change (circuitData x).states.length = _; rw [dataStates,List.length_replicate]
  have countTapes : shape.tapes.length = tapes := by change (circuitData x).tapes.length = _; rw [dataTapes,List.length_replicate]
  have simulated := @shapeMachine states tapes shape code countStates countTapes
    stream result streamWidth output (runLabel_length x w) room active (space.eval stream.length) runs
  have stepperEq : stepper = machineCircuit (shape,code.entry.val,machineDispatch code,output) := by
    change machineCircuit (shape,(circuitData x).entry,(circuitData x).dispatch,output) = _
    rw [dataEntry,dataDispatch]
  rw [← stepperEq] at simulated
  let front := wireListFormat (labelAxes x,header x)
  have formatted := wireListFormat_correct (labelAxes x) (header x) w width
  have fed : front.eval w = stream := formatted.2.trans (labelInput_eq x w).symm
  have connects : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front w,fed,simulated.2.1]
  change (front.plug stepper).valid = true ∧ (front.plug stepper).inputWidth = _ ∧ (front.plug stepper).eval w = _
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connects, rfl,?_⟩
  rw [eval_plug _ _ _ formatted.1 simulated.1 connects,fed]
  exact simulated.2.2.2

ptime_encoding labelWiringEncoding : LabelWiring
ptime_encoding labelClockFrameEncoding : LabelWiring × List Unit
ptime_encoding attachLabelEncoding : Instance × BooleanCircuit

ptime_compile colorCircuitWithClock
ptime_compile attachLabel

private def wiringData (w : LabelWiring) : GridCircuitData := w.1
ptime_compile_compact wiringData

set_option maxHeartbeats 1800000 in
noncomputable def spernerInstanceCertificate :
    @Certificate Instance (fun _ => KuhnSperner.Instance) Instance.binaryEncoding
      (fun _ => KuhnSperner.Instance.binaryEncoding) spernerInstance := by
  let instanceIdentity := Certificate.identity Instance.binaryEncoding
  let quoted := BooleanCircuit.encodeAsBitListCertificate Instance.binaryEncoding gridTransitionOutputEncoding
    gridTransitionOutputEncoding_agrees
  let prefixCert : @Certificate Instance (fun _ => Bits) Instance.binaryEncoding
      (fun _ => gridTransitionOutputEncoding) header := prependStaircaseHeader_tm_certificate.comp quoted
  let sourceFrame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro bits axes
      change constructor 0 (gridTransitionOutputEncoding.encode bits ++ (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let source := (sourceFrame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair prefixCert labelAxes_tm_certificate)
  let dataFrame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro data args
      change constructor 0 (gridCircuitDataEncoding.encode data ++ (gridSourceDataEncoding.encode args ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let fixed := constantCertificate Instance.binaryEncoding gridCircuitDataEncoding static
  let data := (dataFrame.adapt completeStaircaseProbeData_tm_certificate).comp (PairCertificate.pair fixed source)
  let wiringFrame : PairInput gridCircuitDataEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical labelWiringEncoding (by
      intro data axes
      change constructor 0 (gridCircuitDataEncoding.encode data ++ (CircuitClock.axisEncoding.encode axes ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let wiring := (wiringFrame.adapt (Certificate.identity labelWiringEncoding)).comp
    (PairCertificate.pair data labelOutputAxes_tm_certificate)
  let ticks : @Certificate LabelWiring (fun _ => List Unit) labelWiringEncoding (fun _ => CircuitClock.axisEncoding)
      (fun w => CircuitClock.ticks time w.1.inputAxes) :=
    ((CircuitClock.ticksCertificate time).comp circuitClockAxes_tm_certificate).comp wiringData_tm_certificate
  let clockFrame : PairInput labelWiringEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical labelClockFrameEncoding (by
      intro wiring ticks
      change constructor 0 (labelWiringEncoding.encode wiring ++ (CircuitClock.axisEncoding.encode ticks ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let c := ((clockFrame.adapt colorCircuitWithClock_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity labelWiringEncoding) ticks)).comp wiring
  let shapeFrame : PairInput Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical attachLabelEncoding (by
      intro x c
      change constructor 0 (Instance.binaryEncoding.encode x ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (shapeFrame.adapt attachLabel_tm_certificate).comp (PairCertificate.pair instanceIdentity c)

end TFNP.Brouwer
