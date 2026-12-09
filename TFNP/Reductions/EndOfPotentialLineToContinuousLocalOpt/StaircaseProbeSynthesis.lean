import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeBuilder
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # The generated Boolean circuit computes the staircase stencil -/

namespace TFNP.MeteredSubdivision

open PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow LinearFixpoint

abbrev ProbeInput := EndOfPotentialLine.Instance × Bits

theorem staircaseProbeInput_eq (x : EndOfPotentialLine.Instance) (w : Bits) :
    staircaseProbeInputEncoding.encode (x,w) = staircaseProbePrefix x ++ encodeList encodeBool w := by
  change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++ (vertexEncoding.encode w ++ [])) = _
  have wire : vertexEncoding.encode w = encodeList encodeBool w := gridTransitionOutputEncoding_agrees w
  simp only [constructor,encodeNat_zero,staircaseProbePrefix,wire,
    List.append_nil,List.cons_append,List.nil_append]

noncomputable def staircaseProbeRawCertificate :
    @Certificate ProbeInput (fun _ => Bits) staircaseProbeInputEncoding (fun _ => Raw.encoding)
      runStaircaseProbe := by
  let typed : @Certificate ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
      (fun _ => gridTransitionOutputEncoding) runStaircaseProbe := runStaircaseProbe_tm_certificate
  exact (Raw.deserializeBoolList gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees).comp typed

private noncomputable def probeTapes : Nat :=
  @Certificate.workTapes ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate

private noncomputable def probeStates : Nat :=
  @Certificate.states ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate

noncomputable def probeTime : PolynomialBound :=
  @Certificate.time ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate

private noncomputable def probeSpace : PolynomialBound :=
  @Certificate.space ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate

private noncomputable def probeMachine : MultiTapeTM probeTapes Bool (Fin probeStates) :=
  @Certificate.machine ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate

private noncomputable def probeCode : Code probeTapes (Fin probeStates) := machineCode probeMachine

noncomputable def probeStatic : GridCircuitData :=
  ⟨[],[],[],List.replicate probeStates (),List.replicate probeTapes (),probeCode.entry.val,machineDispatch probeCode⟩

noncomputable def staircaseProbeData (x : EndOfPotentialLine.Instance) : GridCircuitData :=
  completeStaircaseProbeData (probeStatic,staircaseProbeSource x)

noncomputable def staircaseProbeCircuit (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  let data := staircaseProbeData x
  staircaseProbeWithClock (data,CircuitClock.ticks probeTime data.inputAxes)

private theorem probeComputation (x : EndOfPotentialLine.Instance) (w : Bits) :
    let stream := staircaseProbeInputEncoding.encode (x,w)
    probeMachine.ComputesInTimeAndSpace stream (runStaircaseProbe (x,w))
      (probeTime.eval stream.length) (probeSpace.eval stream.length) :=
  @Certificate.correct ProbeInput (fun _ => Bits) staircaseProbeInputEncoding
    (fun _ => Raw.encoding) runStaircaseProbe staircaseProbeRawCertificate (x,w)

attribute [local irreducible] probeStates probeTapes probeTime probeSpace probeMachine

set_option maxHeartbeats 1000000 in
theorem staircaseProbeCircuit_correct (x : EndOfPotentialLine.Instance) (w : Bits)
    (width : w.length = (staircaseProbeAxes x).length) :
    (staircaseProbeCircuit x).valid = true ∧
      (staircaseProbeCircuit x).inputWidth = (staircaseProbeAxes x).length ∧
      (staircaseProbeCircuit x).outputWidth = 45 ∧
      (staircaseProbeCircuit x).eval w = runStaircaseProbe (x,w) := by
  let data := staircaseProbeData x
  let clock := CircuitClock.ticks probeTime data.inputAxes
  let shape : Shape := ⟨data.inputAxes,data.states,data.tapes,clock ++ staircaseProbeOutputAxes⟩
  let stream := staircaseProbeInputEncoding.encode (x,w)
  let result := runStaircaseProbe (x,w)
  let stepper := machineCircuit (shape,probeCode.entry.val,machineDispatch probeCode,staircaseProbeOutputAxes)
  have streamWidth : stream.length = shape.input.length := by
    change (staircaseProbeInputEncoding.encode (x,w)).length =
      (completeStaircaseProbeData (probeStatic,staircaseProbeSource x)).inputAxes.length
    rw [staircaseProbeInput_eq]
    exact (staircaseProbe_inputAxes_length probeStatic x w width).symm
  have outWidth : result.length = staircaseProbeOutputAxes.length := runStaircaseProbe_length _
  have length : 45 ≤ shape.clock.length := by
    change staircaseProbeOutputAxes.length ≤ (clock ++ staircaseProbeOutputAxes).length
    simp
  have room : staircaseProbeOutputAxes.length ≤ shape.clock.length := length
  have live : 0 < shape.clock.length := Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 1 < 45) length)
  have enough : probeTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock ++ staircaseProbeOutputAxes).length
    rw [List.length_append,CircuitClock.ticks_length,show data.inputAxes.length = stream.length from streamWidth.symm]
    exact Nat.le_add_right ..
  have runs : probeCode.machine.ComputesInTimeAndSpace stream result shape.clock.length
      (probeSpace.eval stream.length) := by
    have machineEq : probeCode.machine = probeMachine := machineCode_eq _
    rw [machineEq]
    obtain ⟨terminal,time,space⟩ := probeComputation x w
    exact ⟨terminal,time.mono enough,space⟩
  have states : shape.states.length = probeStates := List.length_replicate ..
  have tapes : shape.tapes.length = probeTapes := List.length_replicate ..
  have simulated := shapeMachine shape probeCode states tapes stream result streamWidth staircaseProbeOutputAxes
    outWidth room live (probeSpace.eval stream.length) runs
  let front := wireListFormat (staircaseProbeAxes x,staircaseProbePrefix x)
  have fmt := wireListFormat_correct (staircaseProbeAxes x) (staircaseProbePrefix x) w width
  have fed : front.eval w = stream := fmt.2.trans (staircaseProbeInput_eq x w).symm
  have connects : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front w,fed,simulated.2.1]
  change (front.plug stepper).valid = true ∧ (front.plug stepper).inputWidth = _ ∧
    (front.plug stepper).outputWidth = _ ∧ (front.plug stepper).eval w = result
  refine ⟨valid_plug _ _ fmt.1 simulated.1 connects,rfl,?_,?_⟩
  · simp only [plug,BooleanCircuit.outputWidth,List.length_map]
    exact simulated.2.2.1.trans (runStaircaseProbe_length (x,w))
  · rw [eval_plug _ _ _ fmt.1 simulated.1 connects,fed]
    exact simulated.2.2.2

end TFNP.MeteredSubdivision
