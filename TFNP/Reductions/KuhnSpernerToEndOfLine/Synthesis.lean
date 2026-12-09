import TFNP.Reductions.KuhnSpernerToEndOfLine.TransitionCertificate
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # Boolean successor and predecessor circuits for KuhnSperner -/

namespace TFNP.KuhnSperner

open Kuhn LinearFixpoint PTime PTime.Encoding PTime.TM PTime.TM.Runtime Turing BooleanCircuit MachineWindow

def wireAxes (x : Instance) : List Unit := (() :: x.axes ++ x.axes).flatMap (fun _ => x.slots)

def wireWidth (x : Instance) : Nat := (2*x.axes.length + 1)*x.slots.length

theorem wireAxes_length (x : Instance) : (wireAxes x).length = wireWidth x := by
  have size (xs ys : List Unit) : (xs.flatMap (fun _ => ys)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons _ tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp only [wireAxes, wireWidth, size, List.length_append, List.length_cons, Nat.two_mul]
  rw [show x.axes.length + 1 + x.axes.length = x.axes.length + x.axes.length + 1 by omega]

private def prefixBits (x : Instance) (outgoing : Bool) : Bits :=
  [false] ++ Instance.binaryEncoding.encode x ++ [false, outgoing]

private theorem transitionInput_eq (x : Instance) (outgoing : Bool) (w : Bits) :
    transitionInputEncoding.encode (x, outgoing, w) = prefixBits x outgoing ++ encodeList encodeBool w := by
  change constructor 0 (Instance.binaryEncoding.encode x ++
    (constructor 0 (encodeBool outgoing ++ (gridTransitionOutputEncoding.encode w ++ [])) ++ [])) = _
  simp only [constructor, encodeNat_zero, prefixBits, encodeBool, gridTransitionOutputEncoding_agrees,
    List.append_nil, List.cons_append, List.nil_append, List.append_assoc]

private noncomputable def tapes : Nat :=
  @Certificate.workTapes TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate
private noncomputable def states : Nat :=
  @Certificate.states TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate
private noncomputable def time : PolynomialBound :=
  @Certificate.time TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate
private noncomputable def space : PolynomialBound :=
  @Certificate.space TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate
private noncomputable def machine : MultiTapeTM tapes Bool (Fin states) :=
  @Certificate.machine TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate
private noncomputable def code : Code tapes (Fin states) := machineCode machine

private noncomputable def static : GridCircuitData :=
  ⟨[], [], [], List.replicate states (), List.replicate tapes (), code.entry.val, machineDispatch code⟩

private noncomputable def circuitData (x : Instance) : GridCircuitData :=
  completeGridCircuitData (static, Instance.binaryEncoding.encode x, wireAxes x)

noncomputable def lineInstance (x : Instance) : EndOfLine.Instance :=
  gridCircuitsWithClock (circuitData x, CircuitClock.ticks time (circuitData x).inputAxes)

private theorem computation (x : Instance) (outgoing : Bool) (w : Bits) :
    let stream := transitionInputEncoding.encode (x, outgoing, w)
    machine.ComputesInTimeAndSpace stream (transition (x, outgoing, w))
      (time.eval stream.length) (space.eval stream.length) :=
  @Certificate.correct TransitionInput (fun _ => Bits) transitionInputEncoding
    (fun _ => Raw.encoding) transition rawTransitionCertificate (x,outgoing,w)

attribute [local irreducible] rawTransitionCertificate static time space tapes states machine

private theorem dataStates (x : Instance) : (circuitData x).states = List.replicate states () := by
  simp only [circuitData,completeGridCircuitData,static]
private theorem dataTapes (x : Instance) : (circuitData x).tapes = List.replicate tapes () := by
  simp only [circuitData,completeGridCircuitData,static]
private theorem dataEntry (x : Instance) : (circuitData x).entry = code.entry.val := by
  simp only [circuitData,completeGridCircuitData,static]
private theorem dataDispatch (x : Instance) : (circuitData x).dispatch = machineDispatch code := by
  simp only [circuitData,completeGridCircuitData,static]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2048 in
theorem lineCircuit_correct (x : Instance) (positive : 0 < x.side) (outgoing : Bool) (w : Bits)
    (width : w.length = wireWidth x) :
    let circuit := if outgoing then (lineInstance x).successor else (lineInstance x).predecessor
    circuit.valid = true ∧ circuit.inputWidth = wireWidth x ∧ circuit.outputWidth = wireWidth x ∧
      circuit.eval w = transition (x, outgoing, w) := by
  let data := circuitData x
  let ticks := CircuitClock.ticks time data.inputAxes
  let shape : Shape := ⟨data.inputAxes, data.states, data.tapes, ticks ++ wireAxes x⟩
  let stream := transitionInputEncoding.encode (x, outgoing, w)
  let result := transition (x, outgoing, w)
  let stepper := machineCircuit (shape, data.entry, data.dispatch, wireAxes x)
  have pins : w.length = (wireAxes x).length := width.trans (wireAxes_length x).symm
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(), (), (), ()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons _ rest ih => simp [ih, Nat.mul_succ]
  have streamWidth : stream.length = shape.input.length := by
    change (transitionInputEncoding.encode (x, outgoing, w)).length = data.inputAxes.length
    rw [transitionInput_eq]
    simp only [prefixBits, data, circuitData, completeGridCircuitData, List.length_append, List.length_map,
      List.length_cons, List.length_nil, four, encodeBoolList_length, pins]
    omega
  have outWidth : result.length = (wireAxes x).length := by
    change (transition (x, outgoing, w)).length = _
    rw [transition_correct x positive, stepGridBits_length]
    exact pins
  have room : (wireAxes x).length ≤ shape.clock.length := by
    change _ ≤ (ticks ++ wireAxes x).length
    simp
  have active : 0 < shape.clock.length := by
    apply lt_of_lt_of_le _ room
    rw [wireAxes_length]
    simp [wireWidth, Instance.slots]
  have enough : time.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (ticks ++ wireAxes x).length
    rw [List.length_append, show ticks.length = time.eval data.inputAxes.length from CircuitClock.ticks_length ..,
      show data.inputAxes.length = stream.length from streamWidth.symm]
    exact Nat.le_add_right ..
  have runs : code.machine.ComputesInTimeAndSpace stream result shape.clock.length (space.eval stream.length) := by
    rw [show code.machine = machine from machineCode_eq _]
    obtain ⟨terminal, cost, used⟩ := computation x outgoing w
    exact ⟨terminal, cost.mono enough, used⟩
  have countStates : shape.states.length = states := by change (circuitData x).states.length = _; rw [dataStates,List.length_replicate]
  have countTapes : shape.tapes.length = tapes := by change (circuitData x).tapes.length = _; rw [dataTapes,List.length_replicate]
  have simulated := @shapeMachine states tapes shape code countStates countTapes
    stream result streamWidth (wireAxes x) outWidth room active (space.eval stream.length) runs
  have stepperEq : stepper = machineCircuit (shape,code.entry.val,machineDispatch code,wireAxes x) := by
    change machineCircuit (shape,(circuitData x).entry,(circuitData x).dispatch,wireAxes x) = _
    rw [dataEntry,dataDispatch]
  rw [← stepperEq] at simulated
  let front := wireListFormat (wireAxes x, prefixBits x outgoing)
  have formatted := wireListFormat_correct (wireAxes x) (prefixBits x outgoing) w pins
  have fed : front.eval w = stream := formatted.2.trans (transitionInput_eq x outgoing w).symm
  have connects : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front w, fed, simulated.2.1]
  have fitted : (if outgoing then (lineInstance x).successor else (lineInstance x).predecessor) = front.plug stepper := by
    cases outgoing <;> rfl
  change (if outgoing then (lineInstance x).successor else (lineInstance x).predecessor).valid = true ∧ _ ∧ _ ∧ _
  rw [fitted]
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connects, wireAxes_length x, ?_, ?_⟩
  · simp only [plug, BooleanCircuit.outputWidth, List.length_map]
    exact simulated.2.2.1.trans (outWidth.trans (wireAxes_length x))
  · rw [eval_plug _ _ _ formatted.1 simulated.1 connects, fed]
    exact simulated.2.2.2

ptime_compile wireAxes

set_option maxHeartbeats 1200000 in
noncomputable def lineInstanceCertificate :
    @Certificate Instance (fun _ => EndOfLine.Instance) Instance.binaryEncoding
      (fun _ => EndOfLine.Instance.binaryEncoding) lineInstance := by
  let literal := BooleanCircuit.encodeAsBitListCertificate Instance.binaryEncoding gridTransitionOutputEncoding
    gridTransitionOutputEncoding_agrees
  let sourceFrame : PairInput gridTransitionOutputEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical gridSourceDataEncoding (by
      intro bits pins
      change constructor 0 (gridTransitionOutputEncoding.encode bits ++ (CircuitClock.axisEncoding.encode pins ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let source := (sourceFrame.adapt (Certificate.identity gridSourceDataEncoding)).comp
    (PairCertificate.pair literal wireAxes_tm_certificate)
  let fixed := constantCertificate Instance.binaryEncoding gridCircuitDataEncoding static
  let dataFrame : PairInput gridCircuitDataEncoding gridSourceDataEncoding :=
    PairInput.ofCanonical gridCircuitSourceFrameEncoding (by
      intro constants source
      change constructor 0 (gridCircuitDataEncoding.encode constants ++ (gridSourceDataEncoding.encode source ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let data := (dataFrame.adapt completeGridCircuitData_tm_certificate).comp (PairCertificate.pair fixed source)
  exact (gridClockCertificate time).comp data

end TFNP.KuhnSperner
